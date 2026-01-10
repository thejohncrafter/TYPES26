#!/usr/bin/env bash
set -euo pipefail
WORKDIR=$(pwd)
cd $WORKDIR/src
agda --latex --latex-dir=$WORKDIR/rendered note.lagda
cd $WORKDIR/rendered
latexmk
