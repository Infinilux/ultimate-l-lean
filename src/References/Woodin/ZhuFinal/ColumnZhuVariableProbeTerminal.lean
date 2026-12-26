import ColumnZhuSmallProbeNamedFormationTop

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- The bounded probe may use a different actual cofinal height
sequence, encoded in a different packet a at every scale.  The
payoff D and both tree signs stay fixed.  The precise top condition,
forcing space, order and size are available to the actual stationary
contradiction. The resulting global pair is genuinely λ-complemented. -/
theorem zhu_fixed_pair_from_variable_woodin_probes
    {w R D lam m Vm:M.Domain}
    (real:Baire_d I w R) (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (lm:M.mem lam m) (regm:M.IsRegularCardinal I m) (strm:M.IsStrongLimitCardinal I m)
    (rm:V_d I m Vm)
    (cofinal:∀α,M.mem α lam→∃δ,M.mem δ lam∧M.mem α δ∧Woodin_d I δ)
    (nonstat:∀ α κ χ δ θ Vχ Vδ Vθ,
      M.mem α κ→M.mem κ χ→M.mem χ δ→M.mem δ θ→M.mem θ lam→
      Woodin_d I δ→V_d I χ Vχ→V_d I δ Vδ→V_d I θ Vθ→
      ∃ a,M.mem a Vm∧∀s:ZhuSmallProbeDraft CM w D lam α χ Vχ Vδ Vm a,
        Fseq_space_d I w κ s.p.val→
        (∀b e,Entry_d M b e s.q.val↔M.mem b s.p.val∧M.mem e s.p.val∧M.MemberSubset e b)→
        ZhuPosetTop s.p.val s.q.val s.σ.val→M.CardinalLessOrEqual I s.p.val κ→
        ¬Cs_stationary_d I w s.X s.S s.C):
    ∃ Y F T S,GroundPair Z w R D lam Y F T S∧
      ∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S:=by
  apply zhu_fixed_pair_from_nonstationary_probes CM real inf cnt
  intro α al
  obtain ⟨κ,κl,ακ,wκ⟩:=cofinal α al
  obtain ⟨χ,χl,κχ,wχ⟩:=cofinal κ κl
  obtain ⟨δ,δl,χδ,wδ⟩:=cofinal χ χl
  obtain ⟨θ,θl,δθ,wθ⟩:=cofinal δ δl
  obtain ⟨wκ0,Vκ,hwκ,wκκ,regκ,strκ,rκ,_⟩:=wκ
  obtain ⟨wχ0,Vχ,hwχ,wχχ,regχ,strχ,rχ,_⟩:=wχ
  have wd:=wδ
  obtain ⟨wδ0,Vδ,hwδ,wδδ,regδ,strδ,rδ,_⟩:=wd
  obtain ⟨wθ0,Vθ,hwθ,wθθ,regθ,strθ,rθ,_⟩:=wθ
  have eqκ:=hwκ.eq_l Z.1 real.1
  have eqχ:=hwχ.eq_l Z.1 real.1
  have eqθ:=hwθ.eq_l Z.1 real.1
  have δm:=regm.isCardinal.1.transitive lam lm δ δl
  obtain ⟨a,am,ns⟩:=nonstat α κ χ δ θ Vχ Vδ Vθ ακ κχ χδ δθ θl wδ rχ rδ rθ
  obtain ⟨s,_,_⟩:=zhu_small_probe_named_formation_with_top CM real.1 inf ακ κχ χδ δθ θl δm
    ⟨regκ.isCardinal,eqκ ▸ wκκ⟩ regδ.isCardinal
    (eqχ ▸ wχχ) regχ strχ (eqθ ▸ wθθ) regθ strθ regm strm rχ rδ rθ rm am ns
  exact ⟨s⟩

#print axioms zhu_fixed_pair_from_variable_woodin_probes
end UltimateL.RouteCol
