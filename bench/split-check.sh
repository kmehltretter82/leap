#!/usr/bin/env bash
cd "$(dirname "$0")/../leap"; cargo check --release --bin leap-elab --tests --message-format short > /tmp/check.txt 2>&1; echo "exit $?"; grep -E "error" /tmp/check.txt | head -50; grep -E "src/(build/proof_times|build/recovery|elab/decl|elab/lean_meta/proof|build/driver).*warning" /tmp/check.txt | head; echo split-check-done
