import UltimateL_WoodinGHWoodinWideOuterJoin

/-! Native joins for a subfamily of the HOD table and actual negation,
with exact truth on every real of the ambient universe. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {w S : N.Domain} (hw : N.IsOmega w) (hw' : M.IsOmega (e.map w))

include hw hw' in
theorem gh_wide_inner_union_on {L D : N.Domain} (hf : N.IsSetFunction J L)
    (fam : ∀ i c, Rd_entry_d i c L → N.mem i D → N.IsOrdinal i ∧ GhWideCode W w S c) :
    ∃ c : N.Domain, GhWideCode W w S c ∧ ∀ x : M.Domain,
      GhWideCodeRead Z (e.map w) (e.map S) (e.map c) x ↔
      ∃ i d : N.Domain, N.mem i D ∧ Rd_entry_d i d L ∧ GhWideCodeRead Z (e.map w) (e.map S) (e.map d) x := by
  obtain ⟨H,hr⟩ := ZF.exists_restriction W J L D
  have fn : N.IsSetFunction J H := ⟨hr.1,fun i d b id ib =>
    hf.2 i d b ((hr.2 i d).mp id).2 ((hr.2 i b).mp ib).2⟩
  obtain ⟨z,empty,zw⟩ := hw.1.1
  obtain ⟨c,_,ok,read⟩ := gh_wide_inner_join_all_reals Z W e hw hw' empty zw fn
    (fun i d h => fam i d ((hr.2 i d).mp h).2 ((hr.2 i d).mp h).1)
    (E:=z) (fun bad => (empty z bad).elim)
  refine ⟨c,ok,fun x => ?_⟩
  have view := read x
  simp only [empty z,false_and,not_false_eq_true,true_and,false_or] at view
  refine view.trans ⟨?_,?_⟩
  · rintro ⟨i,d,id,h⟩
    exact ⟨i,d,((hr.2 i d).mp id).1,((hr.2 i d).mp id).2,h⟩
  · rintro ⟨i,d,ii,id,h⟩
    exact ⟨i,d,(hr.2 i d).mpr ⟨ii,id⟩,h⟩

include hw hw' in
theorem gh_wide_inner_neg_all_reals {c : N.Domain} (ok : GhWideCode W w S c) :
    ∃ d : N.Domain, Bneg_d J w c d ∧ GhWideCode W w S d ∧ ∀ x : M.Domain,
      GhWideCodeRead Z (e.map w) (e.map S) (e.map d) x ↔
      ¬GhWideCodeRead Z (e.map w) (e.map S) (e.map c) x := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtainₛ E,he := ⟪{z}⟫
  obtain ⟨p,hp⟩ := J.total z c
  obtainₛ H,hh := ⟪{p}⟫
  have pair i d : Rd_entry_d i d H ↔ i=z ∧ d=c :=
    ⟨fun ⟨q,k,qh⟩ => J.injective ((hh q).mp qh ▸ k) hp,
      fun ⟨rfl,rfl⟩ => ⟨p,hp,(hh p).mpr rfl⟩⟩
  have fn : N.IsSetFunction J H := ⟨fun q qh => ⟨z,c,((hh q).mp qh).symm ▸ hp⟩,
    fun i d b id ib => ((pair i d).mp id).2.trans ((pair i b).mp ib).2.symm⟩
  obtain ⟨d,j,v,read⟩ := gh_wide_inner_join_all_reals Z W e (S:=S) hw hw' hz zw fn
    (fun i t h => by
      obtain ⟨rfl,rfl⟩ := (pair i t).mp h
      exact ⟨(hw.isOrdinal (ZF.modelsKP W)).mem zw,ok⟩)
    (E:=E) (fun _ => ⟨z,c,(pair z c).mpr ⟨rfl,rfl⟩,fun i b ib => ((pair i b).mp ib).1⟩)
  refine ⟨d,⟨z,E,H,p,hz,he,hp,hh,j⟩,v,fun x => ?_⟩
  have ex : (∃ i t : N.Domain, Rd_entry_d i t H ∧
      GhWideCodeRead Z (e.map w) (e.map S) (e.map t) x) ↔
      GhWideCodeRead Z (e.map w) (e.map S) (e.map c) x :=
    ⟨fun ⟨i,t,it,yes⟩ => ((pair i t).mp it).2 ▸ yes,
      fun h => ⟨z,c,(pair z c).mpr ⟨rfl,rfl⟩,h⟩⟩
  simpa only [ex,(he z).mpr rfl,true_and,not_true,false_and,or_false] using read x

#print axioms gh_wide_inner_union_on
#print axioms gh_wide_inner_neg_all_reals
end UltimateL.Intro.RankMarker
