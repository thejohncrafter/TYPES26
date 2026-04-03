#!/usr/bin/env bash
set -euo pipefail
WORKDIR=$(pwd)
cd $WORKDIR/src
agda --html --html-dir=$WORKDIR/rendered index.agda
agda --latex --latex-dir=$WORKDIR/abstract note.lagda
cd $WORKDIR/abstract
latexmk
cp note.pdf $WORKDIR/abstract.pdf
