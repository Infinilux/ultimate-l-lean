import UBBooleanLabels
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate BoolTrue / boolTrue_m (h j α s V) in M using Z, Z.1, I :=
  ⟪∃ p ∈ V, BoolAddress(h,j,α,s,p)⟫

structure BoolDiagram (w Y h τ F T k H U a b c d dleft E N L : M.Domain) : Prop where
  bij : M.IsSetBijectionFromTo I h τ F
  ordinalIndex : M.IsOrdinal τ
  typeBound : M.IsOrdinal k
  stageBound : M.IsOrdinal H
  sourceSub : M.MemberSubset T F
  aK : M.mem a k
  bK : M.mem b k
  cK : M.mem c k
  dK : M.mem d k
  ab : M.mem a b
  bc : M.mem b c
  cd : M.mem c d
  states : ∀ p, M.mem p U ↔ BoolState Z h k H T p
  well : Wf_rel_d U E
  edges : ∀ q p, Rd_entry_d q p E ↔ M.mem q U ∧ M.mem p U ∧ BoolEdge Z w Y h a b c d q p
  leafFunction : M.IsSetFunction I L
  neg : ∀ p, M.mem p N ↔ M.mem p U ∧ ¬ ∃ α s, BoolAddress Z h a α s p
  labels : ∀ p v, Rd_entry_d p v L ↔ M.mem p U ∧ (∃ α s, BoolAddress Z h a α s p ∧ Fseq_recode_d I dleft s v)
  atomTotal : ∀ p α s, M.mem p U → BoolAddress Z h a α s p → ∃ v, Rd_entry_d p v L

include Z in
theorem diagram_address {w Y h τ F T k H U a b c d dleft E N L j α s : M.Domain}
    (D : BoolDiagram Z w Y h τ F T k H U a b c d dleft E N L)
    (jk : M.mem j k) (αH : M.mem α H) (st : M.mem s T) :
    ∃ p, M.mem p U ∧ BoolAddress Z h j α s p := by
  obtain ⟨p,pa⟩ := bool_address_exists Z D.bij D.ordinalIndex (D.typeBound.mem jk)
    (D.stageBound.mem αH) (D.sourceSub s st)
  exact ⟨p,(D.states p).mpr ⟨j,jk,α,αH,s,st,pa⟩,pa⟩

include Z in
theorem bool_true_at {h τ F j α s V p : M.Domain} (bij : M.IsSetBijectionFromTo I h τ F)
    (pa : BoolAddress Z h j α s p) : BoolTrue Z h j α s V ↔ M.mem p V := by
  exact ⟨fun ⟨q,qv,qa⟩ => (bool_address_unique Z bij qa pa) ▸ qv,
    fun pv=>⟨p,pv,pa⟩⟩

include Z in
theorem bool_diagram_semantics {w Y h τ F T k H U a b c d dleft E N L x V : M.Domain}
    (D : BoolDiagram Z w Y h τ F T k H U a b c d dleft E N L)
    (sem : Bsem_d I U E N L x V) :
    ∀ α, M.mem α H → ∀ s, M.mem s T →
      (BoolTrue Z h a α s V ↔ SuslinCompatible Z dleft s x) ∧
      (BoolTrue Z h b α s V ↔ ¬ SuslinCompatible Z dleft s x) ∧
      (BoolTrue Z h d α s V ↔ ¬ ∃ t, M.mem t T ∧ Tb_step_d w Y s t ∧ BoolTrue Z h c α t V) ∧
      (BoolTrue Z h c α s V ↔ SuslinCompatible Z dleft s x ∧
        ∀ β, M.mem β α → ∃ t, M.mem t T ∧ Tb_step_d w Y s t ∧ BoolTrue Z h c β t V) := by
  have neab : a≠b := fun eq => KP.mem_irrefl_d K b (eq ▸ D.ab)
  have nebc : b≠c := fun eq => KP.mem_irrefl_d K c (eq ▸ D.bc)
  have necd : c≠d := fun eq => KP.mem_irrefl_d K d (eq ▸ D.cd)
  have ac := (D.typeBound.mem D.cK).transitive b D.bc a D.ab
  have bd := (D.typeBound.mem D.dK).transitive c D.cd b D.bc
  have ad := (D.typeBound.mem D.dK).transitive c D.cd a ac
  have neac : a≠c := fun eq => KP.mem_irrefl_d K c (eq ▸ ac)
  have nebd : b≠d := fun eq => KP.mem_irrefl_d K d (eq ▸ bd)
  have nead : a≠d := fun eq => KP.mem_irrefl_d K d (eq ▸ ad)
  have pos_at j α s p (pu : M.mem p U) (pa : BoolAddress Z h j α s p) :
      (∃ v, Rd_entry_d p v L) → j=a := by
    rintro ⟨v,pv⟩
    obtain ⟨_,β,t,pt,rv⟩ := (D.labels p v).mp pv
    exact (bool_address_inj Z D.bij pa pt).1
  have neg_at j α s p (pu : M.mem p U) (pa : BoolAddress Z h j α s p) (ne : j≠a) :
      M.mem p V ↔ ¬ ∃ q, M.mem q U ∧ Rd_entry_d q p E ∧ M.mem q V := by
    have pn := (D.neg p).mpr ⟨pu,fun ⟨β,t,pt⟩=>ne (bool_address_inj Z D.bij pa pt).1⟩
    have noL : ¬ ∃ v, Rd_entry_d p v L := fun h=>ne (pos_at j α s p pu pa h)
    have noLit : ¬ Blit_d I L x p := fun ⟨v,pv,_⟩=>noL ⟨v,pv⟩
    have noU : ¬ Buni_d I N L p := fun h=>h.1 pn
    simpa only [noLit,pn,noU,false_or,true_and,false_and,or_false] using bsem_node_l I sem pu
  have located q j α s (qu : M.mem q U) (qa : BoolAddress Z h j α s q) :
      M.mem j k ∧ M.mem α H ∧ M.mem s T := by
    obtain ⟨l,lk,β,βH,t,tt,qt⟩ := (D.states q).mp qu
    obtain ⟨rfl,rfl,rfl⟩ := bool_address_inj Z D.bij qa qt
    exact ⟨lk,βH,tt⟩
  have atom α (αH : M.mem α H) s (st : M.mem s T) :
      BoolTrue Z h a α s V ↔ SuslinCompatible Z dleft s x := by
    obtain ⟨p,pu,pa⟩ := diagram_address Z D D.aK αH st
    obtain ⟨v,pv⟩ := D.atomTotal p α s pu pa
    have pn : ¬ M.mem p N := fun h=>((D.neg p).mp h).2 ⟨α,s,pa⟩
    obtain ⟨_,β,t,pt,rec⟩ := (D.labels p v).mp pv
    obtain ⟨_,rfl,rfl⟩ := bool_address_inj Z D.bij pa pt
    refine (bool_true_at Z D.bij pa).trans ((bsem_leaf_l I sem D.leafFunction pu pn pv).trans ?_)
    exact ⟨fun vx=>⟨v,rec,vx⟩,fun ⟨v',rc,vx⟩=>(rec.unique_l I Z.1 rc).symm ▸ vx⟩
  have nonatomic α (αH : M.mem α H) s (st : M.mem s T) :
      BoolTrue Z h b α s V ↔ ¬ SuslinCompatible Z dleft s x := by
    obtain ⟨p,pu,pa⟩ := diagram_address Z D D.bK αH st
    obtain ⟨q,qu,qa⟩ := diagram_address Z D D.aK αH st
    have child : (∃ r, M.mem r U ∧ Rd_entry_d r p E ∧ M.mem r V) ↔ M.mem q V := by
      constructor
      · rintro ⟨r,ru,rp,rv⟩
        obtain ⟨_,_,j,γ,t,l,β,u,pp,rr,ty⟩ := (D.edges r p).mp rp
        obtain ⟨rfl,rfl,rfl⟩ := bool_address_inj Z D.bij pa pp
        rcases ty with ⟨_,rfl,rfl,rfl⟩|⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
        · exact (bool_address_unique Z D.bij rr qa) ▸ rv
        · exact (nebc eq).elim
        · exact (nebc eq).elim
        · exact (nebd eq).elim
      · intro qv
        exact ⟨q,qu,(D.edges q p).mpr ⟨qu,pu,b,α,s,a,α,s,pa,qa,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,qv⟩
    exact (bool_true_at Z D.bij pa).trans ((neg_at b α s p pu pa neab.symm).trans
      (not_congr (child.trans ((bool_true_at Z D.bij qa).symm.trans (atom α αH s st)))))
  have nochild α (αH : M.mem α H) s (st : M.mem s T) :
      BoolTrue Z h d α s V ↔ ¬ ∃ t, M.mem t T ∧ Tb_step_d w Y s t ∧ BoolTrue Z h c α t V := by
    obtain ⟨p,pu,pa⟩ := diagram_address Z D D.dK αH st
    refine (bool_true_at Z D.bij pa).trans ((neg_at d α s p pu pa nead.symm).trans (not_congr ?_))
    constructor
    · rintro ⟨q,qu,qp,qv⟩
      obtain ⟨_,_,j,γ,t,l,β,u,pp,qq,ty⟩ := (D.edges q p).mp qp
      obtain ⟨rfl,rfl,rfl⟩ := bool_address_inj Z D.bij pa pp
      rcases ty with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩|⟨_,rfl,rfl,step⟩
      · exact (nebd eq.symm).elim
      · exact (necd eq.symm).elim
      · exact (necd eq.symm).elim
      · exact ⟨u,(located q _ α u qu qq).2.2,step,(bool_true_at Z D.bij qq).mpr qv⟩
    · rintro ⟨t,tt,step,tv⟩
      obtain ⟨q,qu,qa⟩ := diagram_address Z D D.cK αH tt
      exact ⟨q,qu,(D.edges q p).mpr ⟨qu,pu,d,α,s,c,α,t,pa,qa,.inr (.inr (.inr ⟨rfl,rfl,rfl,step⟩))⟩,
        (bool_true_at Z D.bij qa).mp tv⟩
  intro α αH s st
  refine ⟨atom α αH s st,nonatomic α αH s st,nochild α αH s st,?_⟩
  obtain ⟨p,pu,pa⟩ := diagram_address Z D D.cK αH st
  have child : (∃ q, M.mem q U ∧ Rd_entry_d q p E ∧ M.mem q V) ↔
      ¬ SuslinCompatible Z dleft s x ∨
      ∃ β, M.mem β α ∧ ¬ ∃ t, M.mem t T ∧ Tb_step_d w Y s t ∧ BoolTrue Z h c β t V := by
    constructor
    · rintro ⟨q,qu,qp,qv⟩
      obtain ⟨_,_,j,γ,t,l,β,u,pp,qq,ty⟩ := (D.edges q p).mp qp
      obtain ⟨rfl,rfl,rfl⟩ := bool_address_inj Z D.bij pa pp
      rcases ty with ⟨eq,_⟩|⟨_,rfl,rfl,rfl⟩|⟨_,rfl,bl,rfl⟩|⟨eq,_⟩
      · exact (nebc eq.symm).elim
      · exact .inl ((nonatomic α αH s st).mp ((bool_true_at Z D.bij qq).mpr qv))
      · exact .inr ⟨β,bl,(nochild β (D.stageBound.transitive α αH β bl) s st).mp ((bool_true_at Z D.bij qq).mpr qv)⟩
      · exact (necd eq).elim
    · intro h
      rcases h with h|⟨β,bl,h⟩
      · obtain ⟨q,qu,qa⟩ := diagram_address Z D D.bK αH st
        exact ⟨q,qu,(D.edges q p).mpr ⟨qu,pu,c,α,s,b,α,s,pa,qa,.inr (.inl ⟨rfl,rfl,rfl,rfl⟩)⟩,
          (bool_true_at Z D.bij qa).mp ((nonatomic α αH s st).mpr h)⟩
      · have βH := D.stageBound.transitive α αH β bl
        obtain ⟨q,qu,qa⟩ := diagram_address Z D D.dK βH st
        exact ⟨q,qu,(D.edges q p).mpr ⟨qu,pu,c,α,s,d,β,s,pa,qa,.inr (.inr (.inl ⟨rfl,rfl,bl,rfl⟩))⟩,
          (bool_true_at Z D.bij qa).mp ((nochild β βH s st).mpr h)⟩
  refine (bool_true_at Z D.bij pa).trans ((neg_at c α s p pu pa neac.symm).trans ((not_congr child).trans ?_))
  classical
  exact ⟨fun h=>⟨Classical.byContradiction (fun n=>h (.inl n)),
    fun β bl=>Classical.byContradiction (fun n=>h (.inr ⟨β,bl,n⟩))⟩,
    fun ⟨cx,step⟩ h=>h.elim (fun n=>n cx) (fun ⟨β,bl,n⟩=>n (step β bl))⟩

#print axioms bool_diagram_semantics
end UltimateL.HODSeat.UBScaleSource
