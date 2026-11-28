#!/bin/bash
: "${LIML_BOX:?set LIML_BOX to the build host}"; : "${LIML_TREE:=lanes/liml-deep2}"
# usage: dev/hmtail.sh <dir>   -- has the detached Holmake finished, and the tail of its log
tag=$(echo $1 | tr / _)
ssh $LIML_BOX "test -e ~/$LIML_TREE/run/$tag.done && echo rc=\$(cat ~/$LIML_TREE/run/$tag.done) || echo STILL-RUNNING; tail -n ${TAIL:-40} ~/$LIML_TREE/logs/hm-$tag.log"
