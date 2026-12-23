import UltimateL_WoodinGHBlockOrder

/-! # The Kleene–Brouwer ordering for internal finite ordinal words

An undefined digit compares above every ordinal letter. The same formula
compares two words in any restriction of the carrier, without parameters
for a ranking of the tree. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P A B u v w i j R : M.Domain}
    (hw : M.IsOmega ω) (op : M.IsOrdinal P)
    (words : ∀ u, M.mem u A → ∃ n, M.mem n ω ∧ Fn0_d n P u)

set_predicate GhAgree / ghAgree_m (i u v) in M :=
  ⟪∀ j ∈ i, ∀ a, rd_entry0_sat_l(j,a,u) ↔ rd_entry0_sat_l(j,a,v)⟫

set_predicate GhBefore / ghBefore_m (n u v) in M :=
  ⟪∃ i ∈ n, GhAgree(i,u,v) ∧ ∃ a, rd_entry0_sat_l(i,a,u) ∧
    ∀ b, rd_entry0_sat_l(i,b,v) → a ∈ b⟫

set_predicate GhKB / ghKB_m (ω A R) in M :=
  ⟪∀ p, p ∈ R ↔ ∃ u ∈ A, ∃ v ∈ A, kpair0_sat_l(p,u,v) ∧ GhBefore(ω,u,v)⟫

include Z in
theorem gh_kb_exists (ω A : M.Domain) : ∃ R, GhKB (M := M) ω A R := by
  obtainₛ R,rel,read := ⟪u, v ∈ A | GhBefore(ω,u,v)⟫ using J
  refine ⟨R,fun p => ⟨?_,?_⟩⟩
  · intro pr
    obtain ⟨u,v,pair⟩ := rel.1 p pr
    obtain ⟨ua,va,h⟩ := (read u v).mp ⟨p,pair,pr⟩
    exact ⟨u,ua,v,va,pair,h⟩
  · rintro ⟨u,ua,v,va,pair,h⟩
    obtain ⟨q,qr,mem⟩ := (read u v).mpr ⟨ua,va,h⟩
    exact kpair_unique_l M Z.1 qr pair ▸ mem

include Z in
theorem gh_kb_read (kb : GhKB (M := M) ω A R) :
    Rd_entry_d u v R ↔ M.mem u A ∧ M.mem v A ∧ GhBefore ω u v := by
  constructor
  · rintro ⟨p,pair,pr⟩
    obtain ⟨a,ha,b,hb,pab,h⟩ := (kb p).mp pr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pab
    exact ⟨ha,hb,h⟩
  · rintro ⟨ua,va,h⟩
    obtain ⟨p,pair⟩ := J.total u v
    exact ⟨p,pair,(kb p).mpr ⟨u,ua,v,va,pair,h⟩⟩

include Z op words in
theorem gh_before_cases (ua : M.mem u A) (va : M.mem v A) (oi : M.IsOrdinal i) :
    GhAgree i u v ∨ GhBefore i u v ∨ GhBefore i v u := by
  obtain ⟨_,_,uf⟩ := words u ua
  obtain ⟨_,_,vf⟩ := words v va
  obtainₛ D,h := ⟪j ∈ i | ¬ ∀ a, rd_entry0_sat_l(j,a,u) ↔ rd_entry0_sat_l(j,a,v)⟫
  by_cases ne : ∃ j, M.mem j D
  · obtain ⟨j,jd,first⟩ := KP.mem_minimal_exists_d K ne
    obtain ⟨ji,diff⟩ := (h j).mp jd
    have eq : GhAgree j u v := fun k kj => Classical.byContradiction fun bad =>
      first k ((h k).mpr ⟨oi.transitive j ji k kj,bad⟩) kj
    have rev : GhAgree j v u := fun k kj a => (eq k kj a).symm
    right
    by_cases left : ∃ a, Rd_entry_d j a u
    · obtain ⟨a,ja⟩ := left
      by_cases other : ∃ b, Rd_entry_d j b v
      · obtain ⟨b,jb⟩ := other
        rcases KP.ordinal_trichotomy_l K (op.mem (uf.bound_l ja).2) (op.mem (vf.bound_l jb).2) with rfl | ab | ba
        · exact (diff fun c => ⟨fun jc => (fn0_function_l K uf).1.2 j a c ja jc ▸ jb,
            fun jc => (fn0_function_l K vf).1.2 j a c jb jc ▸ ja⟩).elim
        · exact .inl ⟨j,ji,eq,a,ja,fun c jc => (fn0_function_l K vf).1.2 j b c jb jc ▸ ab⟩
        · exact .inr ⟨j,ji,rev,b,jb,fun c jc => (fn0_function_l K uf).1.2 j a c ja jc ▸ ba⟩
      · exact .inl ⟨j,ji,eq,a,ja,fun b jb => (other ⟨b,jb⟩).elim⟩
    · have someDigit : ∃ b, Rd_entry_d j b v := Classical.byContradiction fun no =>
        diff fun c => ⟨fun jc => (left ⟨c,jc⟩).elim, fun jc => (no ⟨c,jc⟩).elim⟩
      obtain ⟨b,jb⟩ := someDigit
      exact .inr ⟨j,ji,rev,b,jb,fun a ja => (left ⟨a,ja⟩).elim⟩
  · exact .inl fun j ji => Classical.byContradiction fun bad => ne ⟨j,(h j).mpr ⟨ji,bad⟩⟩

include Z hw op words in
theorem gh_before_trans (wa : M.mem w A) (uv : GhBefore ω u v) (vw : GhBefore ω v w) :
    GhBefore ω u w := by
  obtain ⟨i,iw,lt,a,ia,bound⟩ := uv
  obtain ⟨j,jw,rt,b,jb,final⟩ := vw
  have ow := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ow.mem iw) (ow.mem jw) with rfl | ij | ji
  · obtain ⟨_,_,wf⟩ := words w wa
    exact ⟨i,iw,fun k h c => (lt k h c).trans (rt k h c),a,ia,fun c ic =>
      (op.mem (wf.bound_l ic).2).transitive b (final c ic) a (bound b jb)⟩
  · exact ⟨i,iw,fun k h c => (lt k h c).trans (rt k ((ow.mem jw).transitive i ij k h) c),
      a,ia,fun c ic => bound c ((rt i ij c).mpr ic)⟩
  · exact ⟨j,jw,fun k h c => (lt k ((ow.mem iw).transitive j ji k h) c).trans (rt k h c),
      b,(lt j ji b).mpr jb,final⟩

include Z hw op words in
theorem gh_kb_linear (kb : GhKB (M := M) ω A R) : M.IsSetCodedLinearOrder J R A := by
  have law u v := gh_kb_read Z (u := u) (v := v) kb
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro p pr
    obtain ⟨u,_,v,_,pair,_⟩ := (kb p).mp pr
    exact ⟨u,v,pair⟩
  · intro u _ uu
    obtain ⟨_,_,i,_,_,a,ia,h⟩ := (law u u).mp uu
    exact KP.mem_irrefl_d K a (h a ia)
  · intro u ua v _ w wa uv vw
    exact (law u w).mpr ⟨ua,wa,gh_before_trans Z hw op words wa
      ((law u v).mp uv).2.2 ((law v w).mp vw).2.2⟩
  · intro u ua v va
    rcases gh_before_cases Z op words ua va (hw.isOrdinal K) with same | uv | vu
    · obtain ⟨n,nw,uf⟩ := words u ua
      obtain ⟨m,mw,vf⟩ := words v va
      have eq := (fn0_function_l K uf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K vf).1.1
        (fun j a => ⟨fun ja => (same j ((hw.isOrdinal K).transitive n nw j (uf.bound_l ja).1) a).mp ja,
          fun ja => (same j ((hw.isOrdinal K).transitive m mw j (vf.bound_l ja).1) a).mpr ja⟩)
      subst v
      exact .inl (fun _ => Iff.rfl)
    · exact .inr (.inl ((law u v).mpr ⟨ua,va,uv⟩))
    · exact .inr (.inr ((law v u).mpr ⟨va,ua,vu⟩))

#print axioms gh_kb_exists
#print axioms gh_kb_read
#print axioms gh_before_cases
#print axioms gh_before_trans
#print axioms gh_kb_linear
end UltimateL.Intro.RankMarker
