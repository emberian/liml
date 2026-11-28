#!/bin/bash
# usage: dev/wait.sh <name>   -- block until the detached job's done marker exists
until ssh -o ConnectTimeout=10 hbox "test -e ~/lanes/liml-deep/work/deep/hol/eval/dev/$1.done"; do sleep 10; done
