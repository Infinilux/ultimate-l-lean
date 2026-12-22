import UltimateL_CaptureExact
import UltimateL_PrelimNamed

/-!
# Canonical Skolem choices for the named algebras

Choose the least witness in the coded well-order and use the empty set
as the fallback. Decode *every* internal label over its supplied tuple.
In an ω-standard ambient model this makes every elementary submodel
closed under the resulting single internally coded family of operations.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}


variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {c e C S f a i d s p H : M.Domain}

set_predicate LeastChoice / leastChoiceFormula (ω c A e W p x) in M using I :=
  ⟪Ssk_choice_d(ω,c,A,e,p,x) ∧
    (∀ y ∈ A, Ssk_choice_d(ω,c,A,e,p,y) →
      ¬Formula.satisfies_orderedPairMem_iff(y,x,W))⟫

theorem least_skolem_exists (z : M.Models ZFC) (hw : M.IsOmega ω)
    (c : M.Domain) (ea : M.mem e A) (wo : M.IsSetCodedWellOrder I W A) :
    ∃ C S T D G, Ssk_d I ω c A e C S T D G ∧
      ∀ p x, M.PairMember I p x G → LeastChoice I ω c A e W p x := by
  let Z := ZFC.models_zf_l z
  obtain ⟨C,hC⟩ := scode_exists_l I Z hw
  obtain ⟨S,hS⟩ := ZF.fseq_space_exists_l I Z hw A
  obtainₛ T,hT := ⟪C × ω⟫ using I
  obtainₛ D,hD := ⟪T × S⟫ using I
  let ρ : Env M 5 := ⟨push W (push e (push A (push c (fun _ => ω)))), fun _ => ω⟩
  let φ : BinarySchema 5 := ⟨closedₛ leastChoiceFormula (𝒞 := 𝒞)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have read (p x) : φ.denote ρ p x ↔ LeastChoice I ω c A e W p x := by
    rw [BinarySchema.denote_iff]
    simp only [φ,Definitional.ClosedFormula.erase_of_open,leastChoiceFormula_sat_l I Z.1]
    rfl
  have total : ∀ p, M.mem p D → ∃ x, M.mem x A ∧ φ.denote ρ p x := by
    intro p hp
    obtain ⟨t,ht,s,_,hps⟩ := (hD p).mp hp
    obtain ⟨a,_,i,_,hti⟩ := (hT t).mp ht
    obtainₛ L,hl := ⟪x ∈ A | Ssk_choice_d(ω,c,A,e,p,x)⟫ using I
    have ne : ∃ x, M.mem x L := by
      by_cases he : ∃ x, M.mem x A ∧ Ssk_wit_d I ω c A e a i s x
      · obtain ⟨x,xa,hw⟩ := he
        exact ⟨x,(hl x).mpr ⟨xa,a,i,t,s,hti,hps,Or.inl hw⟩⟩
      · exact ⟨e,(hl e).mpr ⟨ea,a,i,t,s,hti,hps,Or.inr ⟨he,rfl⟩⟩⟩
    obtain ⟨x,hx,min⟩ := wo.least L (fun y hy => ((hl y).mp hy).1) ne
    obtain ⟨xa,sel⟩ := (hl x).mp hx
    refine ⟨x,xa,(read _ _).mpr ⟨sel,?_⟩⟩
    intro y ya sy yx
    rcases min y ((hl y).mpr ⟨ya,sy⟩) with eq|xy
    · cases Z.1.eq_of_same_members _ _ eq
      exact wo.linear.2.1.1 x xa yx
    · exact wo.linear.2.1.1 x xa (wo.linear.2.1.2 x xa y ya x xa xy yx)
  obtain ⟨G,fg,val⟩ := ZFC.uniformize_formula_l I z φ ρ total
  exact ⟨C,S,T,D,G,⟨ea,hC,hS,hT,hD,fg,fun p x h => ((read p x).mp (val p x h)).1⟩,
    fun p x h => (read p x).mp (val p x h)⟩

local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem least_closed (Z : M.Models ZF) (hw : M.IsOmega ω) (std : OmegaStandard M ω)
    (tr : M.TransitiveSet A) (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) W A)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W A)
    (pred : Spred_d I c A W R)
    (op : Ssk_d I ω c A e C S T D G)
    (least : ∀ p x, M.PairMember I p x G → LeastChoice I ω c A e W p x)
    (decode : ∀ y x, M.PairMember I y x W ↔ Rd_entry_d y x W)
    (el : Elem M rd(W) A H) (eh : M.mem e H) : Fc_closed_d I ω T G H := by
  rintro x ⟨d,s,t,p,dω,hs,ht,hp,edge⟩
  obtain ⟨a,ha,i,hi,hti⟩ := (op.labels t).mp ht
  rcases op.value_l I hti hp edge with wit|fallback
  case inr => exact fallback.2.symm ▸ eh
  have xa := op.graph.output_mem_of_pairMember edge
  have noEarlier (y) (ya : M.mem y A) (h : Ssk_wit_d I ω c A e a i s y)
      (yx : Rd_entry_d y x W) : False :=
    (least _ _ edge).2 y ya ⟨a,i,t,s,hti,hp,Or.inl h⟩ ((decode y x).mpr yx)
  obtain ⟨n,F,l,prog⟩ := (op.codes a).mp ha
  obtain ⟨E,space⟩ := ZF.exists_functionSpace Z I ω A
  obtain ⟨L,table⟩ := seval_exists_l I Z A R E F prog.2.1.2.1.1
  have acc := std l (hw.transitive (ZF.modelsKP Z) n prog.2.1.1 l prog.2.2)
  obtain ⟨vars,hv,reified⟩ := reify_step I Z tr
    (coding_of_relation (ZF.modelsKP Z) rel) pred prog.2.1 space table acc prog.2.2
  obtain ⟨f,fill,fn⟩ := senv_fill_exists_l I Z (ω := ω) hs eh
  obtain ⟨m,slots,v,vh,agrees⟩ := name_slots I fn ⟨e,eh⟩ vars hv
  obtain ⟨φ,truth⟩ := reified (m+1) (rebind (M := M) i slots)
  have read (y) (ya : M.mem y A) :
      Ssk_wit_d I ω c A e a i s y ↔ Sat M rd(W) A φ (push y v) := by
    obtain ⟨g,upd,gf⟩ := senv_update_exists_l I Z (fn.mono_target_l I el.1) hi ya
    exact (ssk_wit_decode_l I Z.1 dω (hs.mono_target_l I el.1) fill upd).trans
      ((satisfies_decode_l I Z.1 pred.1 prog space).trans
        (truth g ((space g).mpr gf) _ (rebind_agree I upd agrees)))
  have prs := Presented.fixedParams (r := rd(W)) (A := A) φ v vh
  have mini := prs.conj (((prs.reindex (fun _ => (0 : Fin 2))).conj
    (Presented.ofSat (.rel 0 1))).ex.neg)
  refine mem_of_definable el (mini.unique_value xa ⟨(read x xa).mp wit,?_⟩ ?_)
  · rintro ⟨y,ya,sy,yx⟩
    exact noEarlier y ya ((read _ ya).mpr sy) yx
  · rintro y ya ⟨sy,minimal⟩
    rcases wo.linear.2.2 y ya x xa with eq|yx|xy
    · exact Z.1.eq_of_same_members _ _ eq
    · exact (noEarlier y ya ((read _ ya).mpr sy) yx).elim
    · exact (minimal ⟨x,xa,(read _ xa).mp wit,xy⟩).elim

theorem SkolemGraph.agree {r' : M.Domain → M.Domain → Prop}
    (sk : SkolemGraph I ω A D T G r) (agree : Agree M A r r') :
    SkolemGraph I ω A D T G r' := by
  refine ⟨sk.fn,sk.count,?_⟩
  rintro n φ a ha ⟨u,ua,sat⟩
  obtain ⟨x,ok,edge⟩ := sk.witness φ a ha
    ⟨u,ua,(sat_agree agree φ _ (push_mem ua ha)).mpr sat⟩
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := edge A ha
  have xa := sk.fn.output_mem_of_pairMember e
  exact ⟨x,(sat_agree agree φ _ (push_mem xa ha)).mp ok,edge⟩

variable (zfC : M.Models ZFC) {θ : M.Domain}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfC))

theorem canonical (hw : M.IsOmega ω) (std : OmegaStandard M ω)
    (lim : M.IsLimitOrdinal θ) (rank : V_d I₀ θ A)
    (rel : M.IsSetRelationOn I₀ W A) (wo : M.IsSetCodedWellOrder I₀ W A)
    (ag : Agree M A r rd(W)) :
    ∃ D T G, SkolemGraph I₀ ω A D T G r ∧
      ∀ H, Elem M r A H → Fc_closed_d I₀ ω T G H := by
  let Z := ZFC.models_zf_l zfC
  let K := ZF.modelsKP Z
  have tr := v_transitive_l I₀ rank
  obtain ⟨α,hα⟩ := lim.2.1
  have aa := ZF.v_ordinal_mem_l I₀ Z rank hα
  obtain ⟨u,u0⟩ := num_exists_l K 0
  have ua := v_subset_mem_l I₀ rank aa (B := u) (fun x h => by
    obtain ⟨i,_⟩ := (num_members_l Z.1 u0).mp h
    exact i.elim0)
  obtain ⟨c,R,pred⟩ := spred_exists_l I₀ Z ⟨u,ua⟩ (relation_subset Z lim rank rel)
  obtain ⟨C,S,T,D,G,op,least⟩ := least_skolem_exists I₀ zfC hw c ua wo
  have sk := skolem_of_internal I₀ Z hw tr pred op
  refine ⟨D,T,G,sk.agree I₀ (fun x hx y hy => (ag x hx y hy).symm),?_⟩
  intro H eh
  exact least_closed I₀ Z hw std tr rel wo pred op least (fun _ _ => Iff.rfl)
    (eh.agree ag) (numeral_mem K eh tr ua u0)

theorem canonical_high {a : Parameters M} (std : OmegaStandard M a.omega) (data : a.Data I₀) :
    ∃ D T G, SkolemGraph I₀ a.omega a.high D T G a.relation ∧
      ∀ H, Elem M a.relation a.high H → Fc_closed_d I₀ a.omega T G H := by
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets zfC data).2
  exact canonical zfC p.isOmega std p.limit p.rank p.coded p.well p.agrees

theorem canonical_low {a : Parameters M} (std : OmegaStandard M a.omega) (data : a.Data I₀) :
    ∃ D T G, SkolemGraph I₀ a.omega a.low D T G a.relation ∧
      ∀ H, Elem M a.relation a.low H → Fc_closed_d I₀ a.omega T G H := by
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets zfC data).1
  exact canonical zfC p.isOmega std p.limit p.rank p.coded p.well p.agrees

/-- Minimality of a canonical Skolem hull identifies its contents
with the externally parameter-definable elements. -/
theorem canonical_seed {Y U H : M.Domain} (Z : M.Models ZF)
    (sk : SkolemGraph I ω A D T G r)
    (closed : ∀ L, Elem M r A L → Fc_closed_d I ω T G L)
    (un : M.IsUnionOfTwo U X Y) (seed : Fc_seed_d I ω A T G X Y H)
    (dcl : ∃ L, Dcl M r A U L ∧ Elem M r A L) : Dcl M r A U H := by
  obtain ⟨L,h,el⟩ := dcl
  have ua : Sub M U A := fun t ht =>
    seed.2.2.1 t (((un t).mp ht).elim (seed.1 t) (seed.2.1 t))
  have ul := h.base ua
  have hl := seed.2.2.2.2 L (fun x hx => ul _ ((un x).mpr (Or.inl hx)))
    (fun y hy => ul _ ((un y).mpr (Or.inr hy))) (closed L el)
  have lh := h.minimal (sk.elementary seed.2.2.1 seed.2.2.2.1)
    (fun t ht => ((un t).mp ht).elim (seed.1 t) (seed.2.1 t))
  exact (Z.1.eq_of_same_members L H (fun x => ⟨lh x,hl x⟩)) ▸ h

end UltimateL.CaptureModel
