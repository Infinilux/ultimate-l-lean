import UltimateL_WoodinGHDiagonalExtend

/-! Pull a column chart back to the finite nodes of a projection
tree using an injection on its alphabet. The index map itself is
part of the common parameter. -/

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

def GhNodeChart (w R θ F : M.Domain) : Prop :=
  ∃ G a, M.IsSetFunction J G ∧
    (∀ Y, M.MemberSubset Y F → ∃ r, M.mem r R ∧ Rd_entry_d r Y G) ∧
    GhDefinableColumns Z w R θ G a F

include Z in
theorem gh_word_embedding (fs : Fseq_space_d J w Q F) (space : Fseq_space_d J w P D)
    (inj : M.IsSetInjectionFromTo J f Q P) : M.CardinalLessOrEqual J F D := by
  obtainₛ (point) L,fn,read := ⟪s ∈ F ↦ t ∈ D | Fseq_recode_d(f,s,t)⟫ using J
  case value =>
    intro s sf
    obtain ⟨n,nw,sn⟩ := (fs s).mp sf
    obtain ⟨t,tf,code⟩ := ZF.fseq_compose_l J Z inj.1 sn
    exact ⟨t,(space t).mpr ⟨n,nw,tf⟩,code,fun _ h => code.unique_l J Z.1 h⟩
  refine ⟨L,fn,?_⟩
  intro s t u su tu
  obtain ⟨sf,sc⟩ := (read s u).mp su
  obtain ⟨tf,tc⟩ := (read t u).mp tu
  obtain ⟨_,_,ss⟩ := (fs s).mp sf
  obtain ⟨_,_,tt⟩ := (fs t).mp tf
  have st := (Fseq_recode_d.subset_l J inj ss sc tc).mpr (fun _ h => h)
  have ts := (Fseq_recode_d.subset_l J inj tt tc sc).mpr (fun _ h => h)
  exact Z.1.eq_of_same_members s t fun v => ⟨st v,ts v⟩

set_option maxHeartbeats 2000000 in
theorem gh_node_chart (fs : Fseq_space_d J w Q F)
    (inj : M.IsSetInjectionFromTo J f Q P) (chart : GhDefinableChart Z w R θ P) :
    GhNodeChart Z w R θ F := by
  obtain ⟨D,G,a,space,fn,onto,cols⟩ := chart
  obtain ⟨L,li⟩ := gh_word_embedding Z fs space inj
  obtainₛ W,pow := ⟪𝒫(F)⟫
  obtainₛ V,un := ⟪R ∪ W⟫
  obtainₛ H,rel,read := ⟪r,Y ∈ V | r ∈ R ∧ ∃ A, rd_entry0_sat_l(r,A,G) ∧
    FilterZF.Pull_d(F,L,A,Y)⟫ using J
  have val r Y : Rd_entry_d r Y H ↔ M.mem r R ∧ ∃ A, Rd_entry_d r A G ∧
      FilterZF.Pull_d F L A Y := by
    refine (read r Y).trans ⟨fun k => k.2.2,?_⟩
    rintro ⟨rr,A,ra,pull⟩
    have yh := (pow Y).mpr (fun x xy => ((pull x).mp xy).1)
    exact ⟨(un r).mpr (.inl rr),(un Y).mpr (.inr yh),rr,A,ra,pull⟩
  obtain ⟨b,bl⟩ := J.total a L
  refine ⟨H,b,⟨rel.1,?_⟩,?_,?_⟩
  · intro r Y Y' ry ry'
    obtain ⟨_,A,ra,pull⟩ := (val _ _).mp ry
    obtain ⟨_,A',ra',pull'⟩ := (val _ _).mp ry'
    obtain rfl := fn.2 _ _ _ ra ra'
    exact Z.1.eq_of_same_members _ _ fun v => (pull v).trans (pull' v).symm
  · intro Y yf
    obtainₛ A,im := ⟪d ∈ D | ∃ s ∈ Y, rd_entry0_sat_l(s,d,L)⟫
    obtain ⟨r,rr,ra⟩ := onto A (fun d da => ((im d).mp da).1)
    refine ⟨r,rr,(val r Y).mpr ⟨rr,A,ra,fun s => ?_⟩⟩
    constructor
    · intro sy
      obtain ⟨d,dd,sd⟩ := li.1.2.2 s (yf s sy)
      exact ⟨yf s sy,d,(im d).mpr ⟨dd,s,sy,sd⟩,sd⟩
    rintro ⟨_,d,da,sd⟩
    obtain ⟨_,t,ty,td⟩ := (im d).mp da
    exact li.2 t s d td sd ▸ ty
  intro s sf E col
  obtain ⟨d,dd,sd⟩ := li.1.2.2 s sf
  have orig : GhChartColumn (M := M) R G d E := by
    intro r
    refine (col r).trans (and_congr_right fun rr => ?_)
    constructor
    · rintro ⟨Y,ry,sy⟩
      obtain ⟨_,A,ra,pull⟩ := (val _ _).mp ry
      obtain ⟨_,u,ua,su⟩ := (pull s).mp sy
      exact ⟨A,ra,li.1.1.2 s u d su sd ▸ ua⟩
    rintro ⟨A,ra,da⟩
    obtain ⟨Y,pull⟩ := ed_pull_l Z F L A
    exact ⟨Y,(val r Y).mpr ⟨rr,A,ra,pull⟩,(pull s).mpr ⟨sf,d,da,sd⟩⟩
  obtain ⟨c,cp,p,pt,I,T,idx,ot,pres,law⟩ := cols d dd E orig
  obtain ⟨t,tp⟩ := J.total b s
  obtain ⟨ob,os⟩ := ob_pair_components_l Z t (ob_parameter_l Z t) tp
  obtain ⟨oa,ol⟩ := ob_pair_components_l Z t ob bl
  have od := gh_ob_entry Z li.1.1 os ol sd
  exact ⟨t,tp,p,pt,I,T,idx,ob_trans_l Z (ob_pair_l Z t oa od cp) ot,pres,law⟩

#print axioms gh_word_embedding
#print axioms gh_node_chart
end UltimateL.Intro.RankMarker
