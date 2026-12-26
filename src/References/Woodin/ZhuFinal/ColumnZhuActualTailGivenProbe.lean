import ColumnZhuActualTailExactProbe
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- Use the EXACT provided tail window for the exact last collapse
alphabet of the actual born real. The actual high elementary map is
retained for its later named query sign. -/
theorem zhu_actual_tail_probe_given
    {w Rold Dpoint lam m Vm HF P_low α κ χ δ θ Vχ Vδ Vθ:M.Domain}
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)(inf:M.IsInfiniteCardinal I w lam)
    (wm:M.mem w m)(lm:M.mem lam m)
    (regm:M.IsRegularCardinal I m)(strm:M.IsStrongLimitCardinal I m)(rm:V_d I m Vm)
    (hf:V_d I w HF)
    (lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (tail:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ)
    (ακ:M.mem α κ)(κχ:M.mem κ χ)(χδ:M.mem χ δ)(δθ:M.mem δ θ)(θl:M.mem θ lam)
    (cardκ:M.IsUncountableCardinal I w κ)(cardδ:M.IsCardinal I δ)
    (wχ:M.mem w χ)(regχ:M.IsRegularCardinal I χ)(strχ:M.IsStrongLimitCardinal I χ)
    (wθ:M.mem w θ)(regθ:M.IsRegularCardinal I θ)(strθ:M.IsStrongLimitCardinal I θ)
    (rχ:V_d I χ Vχ)(rδ:V_d I δ Vδ)(rθ:V_d I θ Vθ):
    ∃ s:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w Dpoint lam α,
      s.κ=κ∧Nonempty (ZhuProbeHighData CM s Vm (tail.orig.s 8).val):=by
  have δm:=regm.isCardinal.1.transitive lam lm δ (inf.1.1.transitive θ θl δ δθ)
  exact zhu_small_probe_named_formation_with_top CM real.1 inf ακ κχ χδ δθ θl δm
    cardκ cardδ wχ regχ strχ wθ regθ strθ regm strm rχ rδ rθ rm (tail.orig.s 8).property
    (fun s _ _ top _=>zhu_actual_tail_nonstationary CM real rd wm lm regm strm rm hf lowtr lowct cnt tail δθ χδ
      wχ regχ strχ rχ rδ s top)

#print axioms zhu_actual_tail_probe_given
end UltimateL.RouteCol
