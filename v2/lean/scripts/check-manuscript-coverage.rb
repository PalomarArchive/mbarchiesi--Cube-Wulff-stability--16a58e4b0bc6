#!/usr/bin/env ruby
# frozen_string_literal: true

require "open3"
require "yaml"

Dir.chdir(File.expand_path("..", __dir__))
usage = "Usage: ruby scripts/check-manuscript-coverage.rb [--lean-only]"
case ARGV
when []
  lean_only = false
when ["--lean-only"]
  lean_only = true
when ["-h"], ["--help"]
  puts usage
  puts "Use --lean-only to skip TeX numbering and label checks."
  exit
else
  abort usage
end

manuscript = YAML.safe_load(File.read("formalization.yaml")).fetch("alignment").fetch("manuscript")
rows = manuscript.fetch("statements")

def check_manuscript(path, rows)
  unless File.file?(path)
    abort "Missing manuscript source #{path}. Use --lean-only to run the Lean checks without the manuscript."
  end
  source = File.read(path)

  # Check each numbered environment by kind and ordinal, including unlabelled remarks.
  counts = Hash.new(0)
  source.scan(/^\s*\\begin\{(theorem|lemma|proposition|corollary|remark)\}(?:\\label\{([^}]+)\})?/) do |kind, label|
    counts[kind] += 1
    heading = "#{kind.capitalize} #{counts[kind]}"
    records = rows.select { |row| row.fetch("source").match?(/\A#{Regexp.escape(heading)}\b/) }
    abort "Missing manuscript entry for #{heading}" if records.empty?
    if label && records.none? { |row| row.fetch("source").include?(label) }
      abort "Missing LaTeX label #{label} in the entries for #{heading}"
    end
  end
  abort "No numbered results found in #{path}" if counts.empty?

  labels = source.scan(/\\label\{([^}]+)\}/).flatten
  rows.each do |row|
    reference = row.fetch("source")
    if (heading = /\A(Theorem|Lemma|Proposition|Corollary|Remark) (\d+)\b/.match(reference))
      abort "Obsolete entry: #{reference}" unless (1..counts[heading[1].downcase]).cover?(heading[2].to_i)
    end
    reference.scan(/\b(?:eq|thm|lem|prop|rem):[\w-]+/).each do |label|
      abort "Unknown manuscript label #{label}" unless labels.include?(label)
    end
  end
  counts.values.sum
end

numbered_results = check_manuscript(manuscript.fetch("source"), rows) unless lean_only

def declarations(rows)
  rows.flat_map { |row| Array(row.fetch("lean")) + Array(row["proof"]) }.uniq
end

def check_lean(mod, commands)
  input = "module\npublic import #{mod}\n#{commands}\n"
  output, status = Open3.capture2e("lake", "env", "lean", "--stdin", stdin_data: input)
  abort "Coverage check failed after importing #{mod}\n#{output}" unless status.success?
end

# Checking each documented import on its own catches a wrong module even
# when another import in the main library happens to expose the same theorem.
# Rows for results that are not formalized have `lean: []` and no module.
rows.reject { |row| declarations([row]).empty? }.group_by { |row| row.fetch("module") }.each do |mod, group|
  check_lean(mod, declarations(group).map { |name| "#check #{name}" }.join("\n"))
end

# Resolve every name again through the public library. Inspect its transitive
# axiom dependencies, including the proof field when the target is a Prop.
names = declarations(rows)
quoted = names.map { |name| "``#{name}" }.join(",\n    ")
pairs = rows.select { |row| row.key?("proof") }.map do |row|
  "(``#{row.fetch('proof')}, ``#{row.fetch('lean')})"
end
check_lean("CubeWulffV2", <<~LEAN)
  import Lean.Util.CollectAxioms
  import Lean.OriginalConstKind
  open Lean in
  run_cmd do
    let pairs : List (Name × Name) := [#{pairs.join(", ")}]
    let targets := pairs.map Prod.snd
    for (proof, target) in pairs do
      unless (← getConstInfo proof).type.getForallBody.getAppFn.isConstOf target do
        throwError "{proof} has a different conclusion from {target}"
    for decl in [#{quoted}] do
      unless targets.contains decl || wasOriginallyTheorem (← getEnv) decl do
        throwError "{decl} needs a proof declaration in the manifest"
      for ax in (← collectAxioms decl) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} depends on {ax}"
LEAN

manuscript_result = lean_only ? "TeX numbering and labels skipped (--lean-only)" :
  "#{numbered_results} numbered manuscript results checked"
puts "#{manuscript_result}. #{rows.size} alignment entries, #{names.size} public declarations, " \
     "#{pairs.size} proof targets checked."
