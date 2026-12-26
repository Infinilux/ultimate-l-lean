import UltimateL_WoodinGHKWDegreePreservation
import YesMetaZFC.Model.Forcing.Extension.Generic

/-! Koellner–Woodin Definition 6.17 as a genuine internally set-sized
forcing. The order checks the old upper function at every newly
appended entry on its actual prefix. The full old model (when
externally enumerated) has a ground-generic filter through each
specified condition; it is not a filter constructed inside the ground. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

set_predicate GhKWPermits / ghKWPermits_m (S F s t) in M using J, Z.1 :=
  ⟪s ⊆ t ∧ ∀ i a, rd_entry0_sat_l(i,a,t) → (¬∃ b, rd_entry0_sat_l(i,b,s)) →
    ∀ h ∈ S, Formula.satisfies_isRestriction_iff(h,t,i) →
      ∀ A, rd_entry0_sat_l(h,A,F) → a ∈ A⟫

set_predicate GhKWThins / ghKWThins_m (S G F) in M using Z.1 :=
  ⟪∀ h ∈ S, ∀ A B, rd_entry0_sat_l(h,A,G) → rd_entry0_sat_l(h,B,F) → A ⊆ B⟫

set_predicate GhKWStrengthens / ghKWStrengthens_m (S p q) in M using Z, Z.1 :=
  ⟪∃ t G s F, kpair0_sat_l(p,t,G) ∧ kpair0_sat_l(q,s,F) ∧
    GhKWPermits(S,F,s,t) ∧ GhKWThins(S,G,F)⟫

set_predicate GhKWOrder / ghKWOrder_m (S B O) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(O) ∧ ∀ p q, rd_entry0_sat_l(p,q,O) ↔
    p ∈ B ∧ q ∈ B ∧ GhKWStrengthens(S,p,q)⟫

private theorem moveEdge {x y i a : M.Domain} (s : M.MemberSubset x y)
    (k : Rd_entry_d i a x) : Rd_entry_d i a y := by
  obtain ⟨j,ij,jx⟩ := k
  exact ⟨j,ij,s j jx⟩

include Z in
theorem gh_kw_thins_refl {S U F : M.Domain} (ff : Fn0_d S U F) : GhKWThins S F F := by
  intro h _ A B ha hb
  exact (fn0_function_l K ff).1.2 h A B ha hb ▸ (fun _ h => h)

theorem gh_kw_thins_trans {S U G H F : M.Domain} (gf : Fn0_d S U G)
    (th : GhKWThins S H G) (tg : GhKWThins S G F) : GhKWThins S H F := by
  intro h hs A C ha hc d da
  obtain ⟨B,_,hb⟩ := gf.2.1 h hs
  exact tg h hs B C hb hc d (th h hs A B ha hb d da)

theorem gh_kw_permits_refl (S F s : M.Domain) : GhKWPermits Z S F s s :=
  ⟨fun _ h => h,fun _ a ia absent => (absent ⟨a,ia⟩).elim⟩

theorem gh_kw_permits_trans {w D U S F G s t v : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w D S) (ts : M.mem t S) (vs : M.mem v S)
    (gf : Fn0_d S U G) (thins : GhKWThins S G F)
    (st : GhKWPermits Z S F s t) (tv : GhKWPermits Z S G t v) : GhKWPermits Z S F s v := by
  obtain ⟨n,nw,tf⟩ := (words t).mp ts
  obtain ⟨_,_,vf⟩ := (words v).mp vs
  refine ⟨fun x xs => tv.1 x (st.1 x xs),?_⟩
  intro i a iv absent h hs r A hA
  by_cases occ : ∃ b, Rd_entry_d i b t
  · obtain ⟨b,ib⟩ := occ
    have it : Rd_entry_d i a t := vf.1.2 i b a (moveEdge tv.1 ib) iv ▸ ib
    have in' := tf.input_mem_of_pairMember it
    have r' : M.IsRestrictionOf J h t i := by
      refine ⟨r.1,fun j b => (r.2 j b).trans ⟨?_,fun hh => ⟨hh.1,moveEdge tv.1 hh.2⟩⟩⟩
      intro ⟨ji,jv⟩
      obtain ⟨c,_,jc⟩ := tf.2.2 j (((hw.isOrdinal K).mem nw).transitive i in' j ji)
      exact ⟨ji,vf.1.2 j c b (moveEdge tv.1 jc) jv ▸ jc⟩
    exact st.2 i a it absent h hs r' A hA
  · obtain ⟨B,_,hB⟩ := gf.2.1 h hs
    exact thins h hs B A hB hA a (tv.2 i a iv occ h hs r B hB)

theorem gh_kw_strengthens_pair {S s F t G p q : M.Domain}
    (tg : KPair_d M p t G) (sf : KPair_d M q s F) :
    GhKWStrengthens Z S p q ↔ GhKWPermits Z S F s t ∧ GhKWThins S G F := by
  constructor
  · rintro ⟨t',G',s',F',a,b,perm,thin⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M a tg
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M b sf
    exact ⟨perm,thin⟩
  · exact fun ⟨h,l⟩ => ⟨t,G,s,F,tg,sf,h,l⟩

theorem gh_kw_poset_for {w D U S V B : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w D S) (upper : M.IsFunctionSpace J V S U)
    (cond : M.IsCartesianProduct J B S V) :
    ∃ O, GhKWOrder Z S B O ∧ Cond_order_d M B O B := by
  obtainₛ O,rel,read := ⟪p,q ∈ B | GhKWStrengthens(S,p,q)⟫ using J
  refine ⟨O,⟨rel.1,read⟩,?_,?_,?_⟩
  · intro p pb
    obtain ⟨s,_,F,fv,sf⟩ := (cond p).mp pb
    exact (read p p).mpr ⟨pb,pb,(gh_kw_strengthens_pair Z sf sf).mpr
      ⟨gh_kw_permits_refl Z _ _ _,gh_kw_thins_refl Z (fn0_of_function_l K ((upper F).mp fv))⟩⟩
  · intro p q r pb qb rb pq qr
    obtain ⟨v,vs,H,_,vh⟩ := (cond p).mp pb
    obtain ⟨t,ts,G,gv,tg⟩ := (cond q).mp qb
    obtain ⟨s,_,F,_,sf⟩ := (cond r).mp rb
    obtain ⟨tv,th⟩ := (gh_kw_strengthens_pair Z vh tg).mp ((read p q).mp pq).2.2
    obtain ⟨st,tf⟩ := (gh_kw_strengthens_pair Z tg sf).mp ((read q r).mp qr).2.2
    have gf := fn0_of_function_l K ((upper G).mp gv)
    exact (read p r).mpr ⟨pb,rb,(gh_kw_strengthens_pair Z vh sf).mpr
      ⟨gh_kw_permits_trans Z hw words ts vs gf tf st tv,gh_kw_thins_trans gf th tf⟩⟩
  · intro p _ edge
    exact (KP.mem_irrefl_d K B ((read p B).mp edge).2.1).elim

theorem gh_kw_prikry_forcing {w R : M.Domain} (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (Y : M.Domain) :
    ∃ D U S V B O, GhKWDegrees Y R D ∧ GhKWMartin Y R D U ∧
      Maximal_d (ℳ:=M) D U ∧ Cc_d w D U ∧ Fseq_space_d J w D S ∧
      M.IsFunctionSpace J V S U ∧ M.IsCartesianProduct J B S V ∧
      GhKWOrder Z S B O ∧ Cond_order_d M B O B ∧ (∃ p,M.mem p B) ∧
      ∀ a : Nat → M.Domain, Function.Surjective a → ∀ p, M.mem p B →
        ∃ G, Generic_d M B O B G ∧ G p := by
  obtain ⟨D,U,dom,law,_,_,ultra,cc⟩ := gh_kw_ultrafilter Z real ad dc Y
  obtain ⟨S,words⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨V,upper⟩ := ZF.exists_functionSpace Z J S U
  obtain ⟨B,cond⟩ := ZF.exists_cartesianProduct Z J S V
  obtain ⟨O,ord,pre⟩ := gh_kw_poset_for Z real.1 words upper cond
  refine ⟨D,U,S,V,B,O,dom,law,ultra,cc,words,upper,cond,ord,pre,?_,
    fun a onto p pb => internal_generic_l pre a onto pb (fun eq => KP.mem_irrefl_d K B (eq ▸ pb))⟩
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨A,au⟩ := ultra.2.1 D ultra.1.2.1
  obtain ⟨s,fn,_⟩ := ZF.exists_constantFunction Z J (source:=o) (target:=D) au
  obtain ⟨F,ff,_⟩ := ZF.exists_constantFunction Z J (source:=S) (target:=U) ultra.1.2.1
  obtain ⟨p,pair⟩ := J.total s F
  exact ⟨p,(cond p).mpr ⟨s,(words s).mpr ⟨o,ow,fn⟩,F,(upper F).mpr ff,pair⟩⟩

#print axioms gh_kw_permits_trans
#print axioms gh_kw_poset_for
#print axioms gh_kw_prikry_forcing
end UltimateL.Intro.RankMarker
