import UltimateL_WoodinGHClubImages
import YesMetaZFC.SetTheory.InnerModel.OD.Parameters

/-! # Internal OD tables obtained by evaluating club images -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ p I L D F : M.Domain}

set_predicate GhClubRow / ghClubRow_m (ω κ p L D s U) in M :=
  ⟪∃ n ∈ ω, ∃ X f Y, Fn0_d(n,ω,s) ∧ rd_entry0_sat_l(s,X,L) ∧
    rd_entry0_sat_l(s,f,D) ∧ Rq_words_d(n,p,Y) ∧ GhClubImage(κ,X,Y,f,U)⟫

set_predicate GhClubTable / ghClubTable_m (ω κ p I L D F) in M :=
  ⟪∀ q, q ∈ F ↔ ∃ s ∈ I, ∃ U, GhClubRow(ω,κ,p,L,D,s,U) ∧ kpair0_sat_l(q,s,U)⟫

structure GhAssignments (ω κ p I L D : M.Domain) : Prop where
  indices : Fseq_space_d J ω ω I
  sources : ∃ B, Fn0_d I B L
  maps : ∃ B, Fn0_d I B D
  values : ∀ s n X f Y, M.mem n ω → Fn0_d n ω s → Rd_entry_d s X L →
    Rd_entry_d s f D → Rq_words_d n p Y → Fn0_d X Y f
  rich : ∀ s X, Rd_entry_d s X L → ∀ C, Oc_club_d κ C →
    ∃ a, M.mem a X ∧ GhInside a C
  partition : ∀ s X, Rd_entry_d s X L → GhPartition (M := M) κ X

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (data : GhAssignments Z ω κ p I L D)

include data in
theorem gh_club_row_unique {s U V : M.Domain}
    (u : GhClubRow (M := M) ω κ p L D s U) (v : GhClubRow (M := M) ω κ p L D s V) :
    U = V := by
  obtain ⟨n,_,X,f,Y,sn,sx,sf,yy,im⟩ := u
  obtain ⟨m,_,B,g,A,sm,sb,sg,aa,im'⟩ := v
  obtain ⟨_,ls⟩ := data.sources
  obtain ⟨_,ds⟩ := data.maps
  obtain rfl := (fn0_function_l K ls).1.2 _ _ _ sx sb
  obtain rfl := (fn0_function_l K ds).1.2 _ _ _ sf sg
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sn).2.1 (fn0_function_l K sm).2.1
  obtain rfl := Z.1.eq_of_same_members Y A fun b => (yy b).trans (aa b).symm
  exact Z.1.eq_of_same_members U V fun a => (im a).trans (im' a).symm

include hw wk reg data in
theorem gh_club_table :
    ∃ B F, Fn0_d I B F ∧ GhClubTable (M := M) ω κ p I L D F ∧
      ∀ s U, Rd_entry_d s U F ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L D s U := by
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw p
  obtainₛ P,hp := ⟪𝒫(G)⟫
  obtainₛ B,hb := ⟪𝒫(P)⟫
  obtainₛ (point) F,ff,read := ⟪s ∈ I ↦ U ∈ B | GhClubRow(ω,κ,p,L,D,s,U)⟫ using J
  case value =>
    intro s hs
    obtain ⟨n,hn,sn⟩ := (data.indices s).mp hs
    obtain ⟨_,ls⟩ := data.sources
    obtain ⟨_,ds⟩ := data.maps
    obtain ⟨X,_,sx⟩ := ls.2.1 s hs
    obtain ⟨f,_,sf⟩ := ds.2.1 s hs
    obtain ⟨Y,yy⟩ := ZF.exists_functionSpace Z J n p
    have words := (rq_words_l Z).mpr yy
    have fn := data.values _ _ _ _ _ hn (fn0_of_function_l K sn) sx sf words
    obtain ⟨U,im,_,_⟩ := gh_image_measure Z hw wk reg (data.rich s X sx) (data.partition s X sx) fn
    have ub : M.mem U B := (hb U).mpr fun A ha => (hp A).mpr fun a h =>
      (gs a).mpr ⟨n,hn,(yy a).mp (((im A).mp ha).1 a h)⟩
    have row : GhClubRow (M := M) ω κ p L D s U :=
      ⟨n,hn,X,f,Y,fn0_of_function_l K sn,sx,sf,words,im⟩
    exact ⟨U,ub,row,fun _ => gh_club_row_unique Z data row⟩
  refine ⟨B,F,fn0_of_function_l K ff,?_,read⟩
  intro q
  constructor
  · intro qf
    obtain ⟨s,hs,U,_,pair⟩ := (fn0_of_function_l K ff).1 q qf
    exact ⟨s,hs,U,((read s U).mp ⟨q,pair,qf⟩).2,pair⟩
  · rintro ⟨s,hs,U,row,pair⟩
    obtain ⟨q',pair',qf⟩ := (read s U).mpr ⟨hs,row⟩
    exact kpair_unique_l M Z.1 pair' pair ▸ qf

include hw wk reg data in
theorem gh_club_row_measure {s U n : M.Domain} (fs : Fn0_d n ω s)
    (row : GhClubRow (M := M) ω κ p L D s U) :
    ∃ Y, Rq_words_d n p Y ∧ Maximal_d (ℳ := M) Y U ∧ Ed_complete_d κ Y U := by
  obtain ⟨m,hm,X,f,Y,sm,sx,sf,yy,im⟩ := row
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K fs).2.1 (fn0_function_l K sm).2.1
  have fn := data.values _ _ _ _ _ hm fs sx sf yy
  obtain ⟨V,im',maxi,comp⟩ := gh_image_measure Z hw wk reg (data.rich s X sx) (data.partition s X sx) fn
  obtain rfl := Z.1.eq_of_same_members U V fun A => (im A).trans (im' A).symm
  exact ⟨Y,yy,maxi,comp⟩

include Z hw in
theorem gh_club_table_od (ok : M.IsOrdinal κ) (op : M.IsOrdinal p)
    (oi : Od_d I) (ol : Od_d L) (od : Od_d D) (table : GhClubTable (M := M) ω κ p I L D F) :
    Od_d F := by
  let ψ : UnarySchema 6 := ⟨closedₛ ghClubTable_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun i => [ω,κ,p,I,L,D].get i,fun _ => ω⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z ω ψ ρ (Fin.cases (ob_ordinal_l Z ω (hw.isOrdinal K))
    (Fin.cases (ob_ordinal_l Z ω ok) (Fin.cases (ob_ordinal_l Z ω op)
    (Fin.cases (ob_of_od_l Z ω oi) (Fin.cases (ob_of_od_l Z ω ol)
    (Fin.cases (ob_of_od_l Z ω od) (fun i => i.elim0))))))) ?_
  intro G
  have law : ψ.denote ρ G ↔ GhClubTable ω κ p I L D G := by
    simp only [ψ,schema_read,ghClubTable_sat_l Z.1]
    rfl
  exact law.trans ⟨fun h => Z.1.eq_of_same_members G F (fun q => (h q).trans (table q).symm),
    fun e => e.symm ▸ table⟩

#print axioms gh_club_row_unique
#print axioms gh_club_table
#print axioms gh_club_row_measure
#print axioms gh_club_table_od
end UltimateL.Intro.RankMarker
