import UltimateL_WoodinKWFibreDense

/-! With an actual G, the complete set of bits of the least putative
escape, or the empty set if none exists, is one member of the old cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 520000
open LargeCardinal Pmax

variable {w D U S E P O I : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G)
local_alias "V" => extension_l M Z P O P G
variable (j : FullMap M V) (old : ∀ a, Gval_d M P O P G a (j.map a))
include f gen j old

theorem gh_kw_fibre_truth {b t X i C : M.Domain} (bg : G b)
    {F : V.Domain} (tf : Qval_d M P O P G t F) (row : GhKWFibreRow (M:=M) P O b t X i C) :
    (∃ p, G p ∧ M.mem p C) ↔ GhKWFirstBit (M:=V) F (j.map X) (j.map i) := by
  let W := preserves_zf_l f.preorder Z gen
  obtain ⟨e,cv,_,_⟩ := check_map_l f.preorder Z gen bg
  have checks (r l) (h : Check_d M b r l) : Qval_d M P O P G l (j.map r) := by
    rw [← (gval_check_map_l f.preorder Z gen bg e cv r _).mp (old r)]
    exact cv r l h
  obtain ⟨a,ci,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 i
  obtain ⟨u,cx,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 X
  have law := gh_kw_fibre_row_law Z row cx ci
  let ρ : Env M 3 := ⟨fun k => [t,u,a].get k,fun _ => t⟩
  let η : Env V 3 := ⟨fun k => [F,j.map X,j.map i].get k,fun _ => F⟩
  have truth := forcing_closed_truth_l Z f.preorder gen ghKWFirstBody gh_kw_first_closed ρ η
    (Fin.cases tf (Fin.cases (checks X u cx) (Fin.cases (checks i a ci) (fun k => k.elim0))))
  refine (exists_congr fun p => and_congr_right fun pg => (law p).trans
    (and_iff_right (gen.proper p pg).1)).trans (truth.trans ?_)
  exact ghKWFirstBit_sat_l W η (.bound 0) (.bound 1) (.bound 2)

include cc small in
theorem gh_kw_fibre_read (F : V.Domain) :
    ∃ q X B, GhKWFibreCut (M:=M) q I X ∧ M.mem B X ∧
      ∀ i, M.mem i I → (M.mem i B ↔ GhKWFirstBit (M:=V) F (j.map X) (j.map i)) := by
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨t,name,tf⟩ := value_name_l F
  obtain ⟨r,rg,s,ss,A,q,X,H,pair,⟨pod,ood,eod,bod,tod,iod,sod⟩,cut,table,dec⟩ :=
    gh_kw_fibre_meets Z f cc small (gen.proper b bg).1 name gen
  obtain ⟨s',_,A',ae,pair'⟩ := (f.cond r).mp (gen.proper r rg).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  have xod := gh_kw_fibre_cut_od Z iod cut
  have hod := gh_kw_fibre_table_od Z pod ood bod tod xod iod table
  obtain ⟨B,bits⟩ := gh_kw_stem_bits Z E I H s
  have bo := gh_kw_stem_bits_od Z iod eod hod sod bits
  have bx := (cut B).mpr ⟨fun i ib => ((bits i).mp ib).1,bo⟩
  obtain ⟨_,fam⟩ := table.1
  have reg := fun i C (ic : Rd_entry_d i C H) => gh_kw_fibre_row_regular Z f.preorder
    (gen.proper b bg).1 name ((table.2 i C).mp ic).2
  have yes (i C) (ic : Rd_entry_d i C H) : M.mem r C ∨ Neg_d M P O P (fun p => M.mem p C) r :=
    (dec i (fam.bound_l ic).1 C ic).imp id fun hn p pr => hn p pr.1 pr.2.2
  have agree := gh_kw_bits_agree Z f fam reg ss (fn0_of_function_l K ((f.upper _).mp ae))
    pair bits yes
  refine ⟨q,X,B,cut,bx,fun i ii => ?_⟩
  obtain ⟨C,_,ic⟩ := fam.2.1 i ii
  refine (agree i C ic).trans (Iff.trans ⟨fun rc => ⟨r,rg,rc⟩,?_⟩
    (gh_kw_fibre_truth Z f gen j old bg tf ((table.2 i C).mp ic).2))
  rintro ⟨p,pg,pc⟩
  obtain ⟨v,vg,vr,vp⟩ := gen.directed r p rg pg
  obtain ⟨vP,vn⟩ := gen.proper v vg
  exact (yes i C ic).resolve_right fun neg => neg v ⟨vP,vn,vr⟩
    ((reg i C ic).1 p v (gen.proper p pg).1 ⟨vP,vn,vp⟩ pc)

#print axioms gh_kw_fibre_truth
#print axioms gh_kw_fibre_read
end UltimateL.Intro.RankMarker
