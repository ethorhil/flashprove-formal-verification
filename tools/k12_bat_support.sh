#!/usr/bin/env bash
# Generates a scratch Lean file that measures the support of K12's BAT group rows (BX-2 sizing).
# Usage: tools/k12_bat_support.sh <outdir>   then:  lake env lean --tstack=262144 <outdir>/K12Supp.lean
# The dry run keeps no group rows (Blk.addRow returns early when dry), so this clones upstream
# Iop/Lkp.lean and the block part of Iop/Wf.lean under other names (LkpC, WfC), with Lkp.leave
# changed to push the row into its group even in the dry run. Rows are then public structure only.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
UP=${UPSTREAM:-$HERE/../../upstream/FlashProve/lean}/OnBytes/Iop

OUT=${1:?outdir}
mkdir -p $OUT
{
  echo 'import OnBytes.Model.Verify'
  echo 'import OnBytes.Slice.BlkBegin'
  echo 'import OnBytes.Key.OneTime'
  echo 'import OnBytes.Iop.Wf'
  echo 'import Lean'
  echo 'set_option maxRecDepth 100000'
  echo 'namespace OnBytes'
  # Lkp clone: body between "namespace Lkp" and "end Lkp"
  sed -n '/^namespace Lkp$/,/^end Lkp$/p' $UP/Lkp.lean \
    | sed -e 's/^namespace Lkp$/namespace LkpC/' -e 's/^end Lkp$/end LkpC/' \
          -e 's/^  Blk.addRow e.group row$/  Blk.onGroup e.group fun G => { G with rows := G.rows.push row }/'
  echo 'end OnBytes'
  # Wf clone
  sed -n '/^namespace OnBytes.Wf$/,/^end OnBytes.Wf$/p' $UP/Wf.lean \
    | perl -pe 's/OnBytes\.Wf\b/OnBytes.WfC/g; s/Lkp\./LkpC./g; s/^(open OnBytes\.Params .*)$/$1\nopen OnBytes.Wf (planesOf Matrix matrixOf runsOk partOk lookupOk partsFit fitsMatrix noGap coversAllRows Block layLoop layFrom layout)/'
  cat $HERE/k12_bat_support.lean
} > $OUT/K12Supp.lean
grep -c "Blk.onGroup e.group" $OUT/K12Supp.lean
