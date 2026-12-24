import UBScaleRootedWitness
import YesMetaZFC.SetTheory.DependentChoice
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1000000 in
/-- Add a single genuine finitary club-avoidance operation to any
existing countable family of Skolem operations. The extra task tag is
the old task set T itself, hence cannot be an old tag. -/
theorem augment_finitary_closure {ω X S T D K f : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω X S)
    (prod : M.IsCartesianProduct I D T S) (fn : M.IsSetFunctionFromTo I K D X)
    (count : M.CardinalLessOrEqual I T ω) (ff : M.IsSetFunctionFromTo I f S X) :
    ∃ T' D' K', M.CardinalLessOrEqual I T' ω ∧ M.IsCartesianProduct I D' T' S ∧
      M.IsSetFunctionFromTo I K' D' X ∧
      ∀ N, M.MemberSubset N X → (Fc_closed_d I ω T' K' N ↔ Fc_closed_d I ω T K N ∧ Fs_closed_d I ω f N) := by
  obtain ⟨U,fin,mem⟩ := ZF.finite_params_l I Z hw (fun _ : Fin 1 => T)
  obtain ⟨T',join⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) T U
  have labels t : M.mem t T' ↔ M.mem t T ∨ t=T :=
    (join t).trans (or_congr Iff.rfl ⟨fun h=>(mem t).mp h |>.elim (fun _ eq=>eq.symm),
      fun eq=>(mem t).mpr ⟨0,eq.symm⟩⟩)
  have count' := ZF.countable_union_two_l I Z hw count (ZF.finite_countable_l I Z hw fin) join
  obtain ⟨D',prod'⟩ := ZF.exists_cartesianProduct Z I T' S
  let ρ : Env M 3 := ⟨fun i=>[T,K,f].get i,fun _=>T⟩
  let ψ : BinarySchema 3 := { code := closedₛ (.existsE (.existsE (.conj
    (kpair_convention_l.code (.bound 3) (.bound 1) .newest)
    (.disj (.conj (.mem (.bound 1) (.bound 4)) (rd_entry0_m (.bound 3) (.bound 2) (.bound 5)))
      (.conj (Formula.extensionalEq (.bound 1) (.bound 4)) (rd_entry0_m .newest (.bound 2) (.bound 6))))))) }
  have read p x : ψ.denote ρ p x ↔ ∃ t s, I.Codes p t s ∧
      (M.mem t T ∧ Rd_entry_d p x K ∨ t=T ∧ Rd_entry_d s x f) := by
    simp only [schema_eval,ψ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      I.realizes,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain ⟨K',fn',rows⟩ := ZFC.uniformize_formula_l I C ψ ρ (X:=D') (Y:=X) (by
    intro p hp
    obtain ⟨t,ht,s,hs,code⟩ := (prod' p).mp hp
    rcases (labels t).mp ht with old | fresh
    · obtain ⟨x,hx,px⟩ := fn.2.2 p ((prod p).mpr ⟨t,old,s,hs,code⟩)
      exact ⟨x,hx,(read p x).mpr ⟨t,s,code,Or.inl ⟨old,px⟩⟩⟩
    · obtain ⟨x,hx,sx⟩ := ff.2.2 s hs
      exact ⟨x,hx,(read p x).mpr ⟨t,s,code,Or.inr ⟨fresh,sx⟩⟩⟩)
  have ir : ¬ M.mem T T := KP.mem_irrefl_d (ZF.modelsKP Z) T
  have oldEdge t s p x (ht : M.mem t T) (hs : M.mem s S) (code : I.Codes p t s)
      (px : M.PairMember I p x K) : M.PairMember I p x K' := by
    obtain ⟨y,_,py⟩ := fn'.2.2 p ((prod' p).mpr ⟨t,(labels t).mpr (.inl ht),s,hs,code⟩)
    obtain ⟨t',s',code',choice⟩ := (read p y).mp (rows p y py)
    obtain ⟨rfl,rfl⟩ := I.injective code code'
    rcases choice with old | fresh
    · exact (fn.1.2 _ _ _ old.2 px) ▸ py
    · exact (ir (fresh.1 ▸ ht)).elim
  have freshEdge s p x (hs : M.mem s S) (code : I.Codes p T s)
      (sx : M.PairMember I s x f) : M.PairMember I p x K' := by
    obtain ⟨y,_,py⟩ := fn'.2.2 p ((prod' p).mpr ⟨T,(labels T).mpr (.inr rfl),s,hs,code⟩)
    obtain ⟨t',s',code',choice⟩ := (read p y).mp (rows p y py)
    obtain ⟨rfl,rfl⟩ := I.injective code code'
    rcases choice with old | fresh
    · exact (ir old.1).elim
    · exact (ff.1.2 _ _ _ fresh.2 sx) ▸ py
  refine ⟨T',D',K',count',prod',fn',fun N sub=>?_⟩
  constructor
  · intro closed
    constructor
    · rintro x ⟨n,s,t,p,hn,hs,ht,code,px⟩
      exact closed x ⟨n,s,t,p,hn,hs,(labels t).mpr (.inl ht),code,oldEdge t s p x ht
        ((space s).mpr ⟨n,hn,hs.mono_target_l I sub⟩) code px⟩
    · intro n s x hn hs sx
      obtain ⟨p,code⟩ := I.total T s
      exact closed x ⟨n,s,T,p,hn,hs,(labels T).mpr (.inr rfl),code,freshEdge s p x
        ((space s).mpr ⟨n,hn,hs.mono_target_l I sub⟩) code sx⟩
  · rintro ⟨old,fresh⟩ x ⟨n,s,t,p,hn,hs,ht,code,px⟩
    obtain ⟨t',s',code',choice⟩ := (read p x).mp (rows p x px)
    obtain ⟨rfl,rfl⟩ := I.injective code code'
    rcases choice with o | f
    · exact old x ⟨n,s,t,p,hn,hs,o.1,code,o.2⟩
    · exact fresh n s x hn hs f.2

#print axioms augment_finitary_closure
end UltimateL.HODSeat.UBScaleSource
