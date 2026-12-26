import UltimateL_WoodinGHVoteAttachSlices

/-! A family of differences of two columns. Each entry admits
a presentation on its own. Almost every difference is nonempty
but no fixed input belongs to the differences almost everywhere. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {o m d : M.Domain}

set_predicate GhEdgeBit / ghEdgeBit_m (o m F G d x) in M :=
  ⟪∃ i j a b, rd_entry0_sat_l(o,i,d) ∧ rd_entry0_sat_l(m,j,d) ∧
    rd_entry0_sat_l(i,a,F) ∧ rd_entry0_sat_l(j,b,F) ∧
    GhContainsWord(G,a,x) ∧ ¬ GhContainsWord(G,b,x)⟫

theorem gh_edge_read (df : M.IsSetFunction J d) (fn : M.IsSetFunction J F)
    (oi : Rd_entry_d o i d) (mj : Rd_entry_d m j d)
    (ia : Rd_entry_d i a F) (jb : Rd_entry_d j b F) :
    GhEdgeBit (M := M) o m F G d x ↔
      GhContainsWord (M := M) G a x ∧ ¬ GhContainsWord (M := M) G b x := by
  refine ⟨?_,fun h => ⟨i,j,a,b,oi,mj,ia,jb,h⟩⟩
  rintro ⟨u,v,c,e,ou,mv,uc,ve,h⟩
  obtain rfl := df.2 _ _ _ oi ou
  obtain rfl := df.2 _ _ _ mj mv
  obtain rfl := fn.2 _ _ _ ia uc
  obtain rfl := fn.2 _ _ _ jb ve
  exact h

variable (chart : GhPointwiseChart Z w R θ P D G)
    (edge : GhEdgeMeasure (M := M) w P n X U o m)
    (inj : M.IsSetInjectionFromTo J F P D)

include real ad dc chart edge inj in
set_option maxHeartbeats 1700000 in
theorem gh_edge_columns (th : Theta J R θ) (dd : M.mem d D) :
    GhPointclass Z w R θ (fun x => M.mem d X ∧ GhEdgeBit (M := M) o m F G d x) := by
  by_cases dx : M.mem d X
  case neg =>
    have top := gh_pc_true Z real ad dc th (gh_word_column_pointclass Z real chart dd)
    exact gh_pc_congr Z (gh_pc_not Z real ad dc th top)
      fun _ _ => iff_of_false (fun no => no trivial) (fun h => dx h.1)
  obtain ⟨_,space,u,_,⟨A,au,active⟩,_⟩ := edge
  obtain ⟨t,ta⟩ := u.2.1 A au
  obtain ⟨_,_,_,_,ot,mt,_⟩ := active t ta
  have tf := (space t).mp (u.1.1 A au t ta)
  have df := (space d).mp dx
  obtain ⟨i,ip,oi⟩ := df.2.1 o (tf.bound_l ot).1
  obtain ⟨j,jp,mj⟩ := df.2.1 m (tf.bound_l mt).1
  obtain ⟨a,da,ia⟩ := inj.1.2.2 i ip
  obtain ⟨b,db,jb⟩ := inj.1.2.2 j jp
  have left := gh_word_column_pointclass Z real chart da
  have right := gh_word_column_pointclass Z real chart db
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th left (gh_pc_not Z real ad dc th right))
  intro x _
  exact (gh_edge_read Z (fn0_function_l K df).1 inj.1.1 oi mj ia jb).symm.trans
    (and_iff_right dx).symm

include chart edge inj in
theorem gh_edge_inhabited :
    ∃ A, M.mem A U ∧ ∀ d, M.mem d A → ∃ x, M.mem x R ∧ GhEdgeBit (M := M) o m F G d x := by
  obtain ⟨_,_,_,_,⟨A,au,active⟩,_⟩ := edge
  refine ⟨A,au,?_⟩
  intro d da
  obtain ⟨i,j,ip,jp,oi,mj,ne⟩ := active d da
  obtain ⟨a,ad',ia⟩ := inj.1.2.2 i ip
  obtain ⟨b,_,jb⟩ := inj.1.2.2 j jp
  obtainₛ B,one := ⟪{a}⟫
  obtain ⟨x,xr,xb⟩ := chart.2.2.1 B (fun y yb => ((one y).mp yb).symm ▸ ad')
  refine ⟨x,xr,i,j,a,b,oi,mj,ia,jb,⟨B,xb,(one a).mpr rfl⟩,?_⟩
  rintro ⟨C,xc,bc⟩
  obtain rfl := chart.2.1.2 _ _ _ xb xc
  obtain rfl := (one b).mp bc
  exact ne (inj.2 i j _ ia jb)

include Z edge in
theorem gh_edge_no_common (G x : M.Domain) (fn : M.IsSetFunction J F) (au : M.mem A U) :
    ¬ ∀ d, M.mem d A → GhEdgeBit (M := M) o m F G d x := by
  obtainₛ B,test := ⟪i ∈ P | ∃ a, rd_entry0_sat_l(i,a,F) ∧ GhContainsWord(G,a,x)⟫
  obtain ⟨_,space,u,_,_,same⟩ := edge
  obtain ⟨d,da,agree⟩ := same B A au
  intro all
  obtain ⟨i,j,a,b,oi,mj,ia,jb,left,right⟩ := all d da
  have df := (space d).mp (u.1.1 A au d da)
  have ib := (test i).mpr ⟨(df.bound_l oi).2,a,ia,left⟩
  obtain ⟨_,c,jc,hit⟩ := (test j).mp ((agree i j oi mj).mp ib)
  obtain rfl := fn.2 _ _ _ jb jc
  exact right hit

#print axioms gh_edge_read
#print axioms gh_edge_columns
#print axioms gh_edge_inhabited
#print axioms gh_edge_no_common
end UltimateL.Intro.RankMarker
