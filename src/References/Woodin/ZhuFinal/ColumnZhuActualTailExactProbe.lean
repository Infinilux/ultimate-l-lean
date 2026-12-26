import ColumnZhuActualTailProbe
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- For the EXACT last collapse alphabet of any born real, build one
actual named probe using a tail starting above its entire source
window. The same fixed Dpoint is used. This is stronger than merely
having probes with cofinally large alphabets. -/
theorem zhu_actual_tail_exact_probe
    {w Rold Dpoint lam m Vm HF P_low α κ:M.Domain}
    (real:Baire_d I w Rold)(rd:M.mem Rold Vm)(inf:M.IsInfiniteCardinal I w lam)
    (wm:M.mem w m)(lm:M.mem lam m)
    (regm:M.IsRegularCardinal I m)(strm:M.IsStrongLimitCardinal I m)(rm:V_d I m Vm)
    (hf:V_d I w HF)
    (lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (cofinal:∀α,M.mem α lam→∃δ,M.mem δ lam∧M.mem α δ∧Woodin_d I δ)
    {dn:Nonempty {x // M.mem x Vm}}{DZ:(rt_model_l Vm dn).Models ZF}
    (source:∀θ,M.mem θ lam→Nonempty (ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ))
    (ακ:M.mem α κ)(κl:M.mem κ lam)(cardκ:M.IsUncountableCardinal I w κ):
    ∃ θ,∃ tail:ZhuActualTailWindow CM (w:=w) (lam:=lam) (m:=m) (Dpoint:=Dpoint) (P_low:=P_low) dn DZ θ,
      M.mem θ lam∧
      ∃ s:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w Dpoint lam α,
        s.κ=κ∧Nonempty (ZhuProbeHighData CM s Vm (tail.orig.s 8).val):=by
  obtain ⟨χ,χl,κχ,wχ⟩:=cofinal κ κl
  obtain ⟨δ,δl,χδ,wδ⟩:=cofinal χ χl
  obtain ⟨θ,θl,δθ,wθ⟩:=cofinal δ δl
  obtain ⟨wχ0,Vχ,hwχ,wχχ,regχ,strχ,rχ,_⟩:=wχ
  obtain ⟨wδ0,Vδ,hwδ,wδδ,regδ,strδ,rδ,_⟩:=wδ
  obtain ⟨wθ0,Vθ,hwθ,wθθ,regθ,strθ,rθ,_⟩:=wθ
  obtain ⟨tail⟩:=source θ θl
  have eqχ:=hwχ.eq_l Z.1 real.1
  have eqθ:=hwθ.eq_l Z.1 real.1
  have δm:=regm.isCardinal.1.transitive lam lm δ δl
  obtain ⟨s,eq,high⟩:=zhu_small_probe_named_formation_with_top CM real.1 inf ακ κχ χδ δθ θl δm
    cardκ regδ.isCardinal (eqχ ▸ wχχ) regχ strχ
    (eqθ ▸ wθθ) regθ strθ regm strm rχ rδ rθ rm (tail.orig.s 8).property
    (fun s _ _ top _=>zhu_actual_tail_nonstationary CM real rd wm lm regm strm rm hf lowtr lowct cnt tail δθ χδ
      (eqχ ▸ wχχ) regχ strχ rχ rδ s top)
  exact ⟨θ,tail,θl,s,eq,high⟩

#print axioms zhu_actual_tail_exact_probe
end UltimateL.RouteCol
