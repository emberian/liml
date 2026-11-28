#!/bin/bash
# usage: dev/hmtail.sh <dir>   -- has the detached Holmake finished, and the tail of its log
tag=$(echo $1 | tr / _)
ssh hbox "test -e ~/lanes/liml-deep2/run/$tag.done && echo rc=\$(cat ~/lanes/liml-deep2/run/$tag.done) || echo STILL-RUNNING; tail -n ${TAIL:-40} ~/lanes/liml-deep2/logs/hm-$tag.log"
