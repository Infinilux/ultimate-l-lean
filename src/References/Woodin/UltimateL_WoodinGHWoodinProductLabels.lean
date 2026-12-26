import UltimateL_WoodinGHWoodinProductRead
import UltimateL_WoodinGHWoodinProductPoint
import UltimateL_WoodinGHWoodinWideTraceOrder

/-! # Each actual product condition has one ambient Borel representative

The representative works for *every* exterior real, not just one real
or one selected generic. Its code belongs to the native full ground.
There are no added choice, scale, reflection, or code premises. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w S : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc
variable (B L : Section I F)
variable (labs : ∀ i : Index I, GhWideTraceLabels Z w S (param params i) i.val (val B i))
    (reps : ∀ i : Index I, GhWideTraceReps Z (param params i) (val B i) (val L i))

include labs reps in
theorem row_code_entry (i : Index I) {q c : M.Domain} (rd : Rd_entry_d q c (val L i)) :
    M.mem q (val B i) ∧ Hb_d (param params i) c ∧ GhWideCode Z w S c ∧
      ∀ x, GhWideAt Z w S (val L i) q x ↔ GhWideCodeRead Z w S c x := by
  have hit := ((reps i).2 q c).mp rd
  obtain ⟨_,d,_,r,hd,ok,_,all⟩ := gh_wide_label_read Z (labs i) (reps i) hit.1
  have eq := ob_eval_unique_l J Z hit.2 (((reps i).2 q d).mp r).2
  exact ⟨hit.1,eq.symm ▸ hd,eq.symm ▸ ok,eq.symm ▸ all⟩

set_predicate ChosenCode / chosenCode_m (f L i c) in M :=
  ⟪∃ q l, rd_entry0_sat_l(i,q,f) ∧ rd_entry0_sat_l(i,l,L) ∧ rd_entry0_sat_l(q,c,l)⟫

include labs reps in
theorem label_section (q : Section I F) (qb : H.mem (germ u.1 q) (germ u.1 B)) :
    ∃ c : Section I F, Large I U fun i => Rd_entry_d (val q i) (val c i) (val L i) := by
  let ψ : BinarySchema 2 := ⟨closedₛ chosenCode_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let η : Env M 2 := ⟨fun j => [q.graph,L.graph].get j,fun _ => F⟩
  have law (i : Index I) c : ψ.denote η i.val c ↔ Rd_entry_d (val q i) c (val L i) := by
    have row : ψ.denote η i.val c ↔ ChosenCode q.graph L.graph i.val c := by
      simp only [ψ,schema_eval,chosenCode_sat_l Z.1]; rfl
    refine row.trans ⟨?_,fun h => ⟨_,_,val_entry q i,val_entry L i,h⟩⟩
    rintro ⟨q',l',iq,il,r⟩
    exact (value_eq Z q (i:=i) iq).symm ▸ (value_eq Z L (i:=i) il).symm ▸ r
  obtain ⟨c,v⟩ := choose_external Z params u ψ η (large_mono ((read_mem Z u.1 q B).mp qb) (fun i h => by
    obtain ⟨_,c,_,r,_,_,_,_⟩ := gh_wide_label_read Z (labs i) (reps i) h
    exact ⟨c,(law i c).mpr r⟩)) (fun i c h => (row_code_entry Z params B L labs reps i ((law i c).mp h)).2.1)
  exact ⟨c,large_mono v fun i => (law i _).mp⟩

include labs reps in
/-- The native Borel representative of a condition, with simultaneous
correctness on every exterior real, obtained from actual local OD codes. -/
theorem external_label_read (space : Fseq_space_d J w w S) (a b q : Section I F)
    (ar : ∀ i : Index I, val a i=w) (br : ∀ i : Index I, val b i=S) (qb : H.mem (germ u.1 q) (germ u.1 B)) :
    ∃ c : Section I F, Rd_entry_d (e.map (germ u.1 q)) (e.map (germ u.1 c)) (e.map (germ u.1 L)) ∧
      GhWideCode Z w S (e.map (germ u.1 c)) ∧ ∀ x, Fn0_d w w x →
      (GhWideCodeRead Z w S (e.map (germ u.1 c)) x ↔ Large I U (fun i => GhWideAt Z w S (val L i) (val q i) x)) := by
  obtain ⟨c,r⟩ := label_section Z params u B L labs reps q qb
  have v := large_mono r fun i h => (row_code_entry Z params B L labs reps i h).2.2.1
  refine ⟨c,(native_entry Z hw dc params u cc q c L).mpr r,(native_wide_valid Z hw dc params u cc space a b c ar br).mpr v,
    fun x fx => (external_wide_read Z hw dc params u cc space a b c ar br v fx).trans ?_⟩
  exact ⟨fun yes => large_mono (large_and u.1 r yes) (fun i h => ((row_code_entry Z params B L labs reps i h.1).2.2.2 x).mpr h.2),
    fun yes => large_mono (large_and u.1 r yes) (fun i h => ((row_code_entry Z params B L labs reps i h.1).2.2.2 x).mp h.2)⟩

include labs reps in
/-- All entries of the actual native label table carry genuine valid codes
and agree with the same point evaluation, even if the specific code was
obtained by pulling an arbitrary entry back from a larger model. -/
theorem external_table_entry (space : Fseq_space_d J w w S) (a b q c : Section I F)
    (ar : ∀ i : Index I, val a i=w) (br : ∀ i : Index I, val b i=S)
    (ent : Rd_entry_d (e.map (germ u.1 q)) (e.map (germ u.1 c)) (e.map (germ u.1 L))) :
    H.mem (germ u.1 q) (germ u.1 B) ∧ GhWideCode Z w S (e.map (germ u.1 c)) ∧ ∀ x, Fn0_d w w x →
      (GhWideCodeRead Z w S (e.map (germ u.1 c)) x ↔ Large I U (fun i => GhWideAt Z w S (val L i) (val q i) x)) := by
  have r := (native_entry Z hw dc params u cc q c L).mp ent
  have v := large_mono r fun i h => (row_code_entry Z params B L labs reps i h).2.2.1
  refine ⟨(read_mem Z u.1 q B).mpr (large_mono r (fun i h => (row_code_entry Z params B L labs reps i h).1)),
    (native_wide_valid Z hw dc params u cc space a b c ar br).mpr v,
      fun x fx => (external_wide_read Z hw dc params u cc space a b c ar br v fx).trans ?_⟩
  exact ⟨fun yes => large_mono (large_and u.1 r yes) (fun i h => ((row_code_entry Z params B L labs reps i h.1).2.2.2 x).mpr h.2),
    fun yes => large_mono (large_and u.1 r yes) (fun i h => ((row_code_entry Z params B L labs reps i h.1).2.2.2 x).mp h.2)⟩

#print axioms label_section
#print axioms external_label_read
#print axioms external_table_entry
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
