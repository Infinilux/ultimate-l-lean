import UltimateL_WoodinGHODCodingCharts
import UltimateL_WoodinGHExitMeasure
import UltimateL_WoodinGHNormThetaZeroPayoff
import UltimateL_WoodinGHBoundedGeneratorPowerset

/-! A native ordinal-definable fine countably complete measure on
countable subsets of the native bounded powerset, in the hard
Θ = θ₀ branch. Both the coding surjection and the push map are actual
sets and OD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhDirectImage / ghDirectImage_m (F X Y) in M :=
  ⟪∀ y, y ∈ Y ↔ ∃ x ∈ X, rd_entry0_sat_l(x,y,F)⟫

private theorem gh_od_image_map {w R Q F D E : M.Domain}
    (hw : M.IsOmega w) (of : Od_d F) (od : Od_d D)
    (_dp : M.IsPowerSetOf D R) (ep : M.IsPowerSetOf E Q)
    (ff : M.IsSetFunctionFromTo J F R Q) :
    ∃ g, Od_d g ∧ Fn0_d D E g ∧ ∀ S T, Rd_entry_d S T g ↔
      M.mem S D ∧ GhDirectImage (M:=M) F S T := by
  let φ : BinarySchema 1 := ⟨closedₛ ghDirectImage_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => w⟩
  obtain ⟨_,g,gf,og,read⟩ := gh_table Z φ hw ρ (fun S T => GhDirectImage (M:=M) F S T)
    (by intro S T; simp only [φ,schema_eval,ghDirectImage_sat_l Z.1]; rfl)
    od (fun _ => of)
    (by intro S sd
        obtainₛ T,t := ⟪y ∈ Q | ∃ x ∈ S, rd_entry0_sat_l(x,y,F)⟫
        exact ⟨T,fun y => (t y).trans ⟨And.right,fun h => ⟨by
          obtain ⟨x,xs,xy⟩ := h
          exact ff.output_mem_of_pairMember xy,h⟩⟩⟩)
    (fun S _ T T' t t' => Z.1.eq_of_same_members T T' fun y => (t y).trans (t' y).symm)
  have gg := fn0_function_l K gf
  refine ⟨g,og,fn0_of_function_l K ⟨gg.1,gg.2.1,fun S sd => ?_⟩,read⟩
  obtain ⟨T,_,st⟩ := gf.2.1 S sd
  refine ⟨T,(ep T).mpr ?_,st⟩
  intro y yt
  obtain ⟨x,xs,xy⟩ := (((read S T).mp st).2 y).mp yt
  exact ff.output_mem_of_pairMember xy

include Z in
private theorem gh_od_push_measure {w D E U f V : M.Domain}
    (hw : M.IsOmega w) (od : Od_d D) (oe : Od_d E) (ou : Od_d U) (of : Od_d f)
    (push : Ed_push_d (M:=M) D E U f V) : Od_d V := by
  let φ : UnarySchema 4 := ⟨closedₛ ed_push_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [D,E,U,f].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ
    (Fin.cases od (Fin.cases oe (Fin.cases ou (Fin.cases of (fun i => i.elim0)))))
  intro W
  have read : φ.denote ρ W ↔ Ed_push_d (M:=M) D E U f W := by
    simp only [φ,schema_eval,ed_push_sat_l Z.1]
    rfl
  exact read.trans ⟨fun h => Z.1.eq_of_same_members W V fun x => (h x).trans (push x).symm,
    fun eq => eq.symm ▸ push⟩

set_option maxHeartbeats 1700000 in
theorem gh_od_fine_of_od_surjection {w R Q F : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (oq : Od_d Q) (of : Od_d F)
    (ff : M.IsSetFunctionFromTo J F R Q) (onto : M.IsSetSurjectiveOnto J F R Q) :
    ∃ E V, Od_d E ∧ Od_d V ∧ GhFineCountable Z w Q E V := by
  obtain ⟨D,U,od,ou,dp,ultra,cc,fine,H,hu,count⟩ := gh_martin_od Z real ad dc
  obtainₛ E,ep := ⟪𝒫(Q)⟫
  have oe := gh_power_od Z oq ep
  obtain ⟨g,og,gf,read⟩ := gh_od_image_map Z real.1 of od dp ep ff
  obtain ⟨V,push,maxV⟩ := ed_push_measure_l Z ultra gf
  refine ⟨E,V,oe,gh_od_push_measure Z real.1 od oe ou og push,ep,maxV,
    gh_push_cc Z push gf cc,?_,?_⟩
  · intro y yq
    obtain ⟨x,xr,xy⟩ := onto y yq
    obtain ⟨C,cu,cx⟩ := fine x xr
    obtainₛ A,a := ⟪T ∈ E | y ∈ T⟫
    obtain ⟨B,pull⟩ := ed_pull_l Z D g A
    refine ⟨A,(push A).mpr ⟨fun t ta => ((a t).mp ta).1,B,
      ultra.1.2.2.1 C B cu ?_ (fun S sb => ((pull S).mp sb).1),pull⟩,
      fun T ta => ((a T).mp ta).2⟩
    intro S sc
    have sd := ultra.1.1 C cu S sc
    obtain ⟨T,te,st⟩ := gf.2.1 S sd
    have yt := (((read S T).mp st).2 y).mpr ⟨x,cx S sc,xy⟩
    exact (pull S).mpr ⟨sd,T,(a T).mpr ⟨te,yt⟩,st⟩
  · obtainₛ B,b := ⟪T ∈ E | ∃ S ∈ H, rd_entry0_sat_l(S,T,g)⟫
    obtain ⟨A,pull⟩ := ed_pull_l Z D g B
    refine ⟨B,(push B).mpr ⟨fun T tb => ((b T).mp tb).1,A,
      ultra.1.2.2.1 H A hu ?_ (fun S sa => ((pull S).mp sa).1),pull⟩,?_⟩
    · intro S sh
      have sd := ultra.1.1 H hu S sh
      obtain ⟨T,te,st⟩ := gf.2.1 S sd
      exact (pull S).mpr ⟨sd,T,(b T).mpr ⟨te,S,sh,st⟩,st⟩
    · intro T tb
      obtain ⟨te,S,sh,st⟩ := (b T).mp tb
      obtain ⟨sr,f,fs,fo⟩ := count S sh
      have law := ((read S T).mp st).2
      have sub : M.MemberSubset T Q := (ep T).mp te
      obtainₛ (point) h,hf,rd := ⟪i ∈ w ↦ y ∈ T |
        ∃ x ∈ S, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(x,y,F)⟫ using J
      case value =>
        intro i iw
        obtain ⟨x,xs,ix⟩ := fs.2.1 i iw
        obtain ⟨y,yq,xy⟩ := ff.2.2 x (sr x xs)
        refine ⟨y,(law y).mpr ⟨x,xs,xy⟩,⟨x,xs,ix,xy⟩,?_⟩
        rintro z ⟨x',xs',ix',xz⟩
        obtain rfl := (fn0_function_l K fs).1.2 i x x' ix ix'
        exact ff.1.2 x y z xy xz
      exact ⟨sub,h,fn0_of_function_l K hf,fun y yt => by
        obtain ⟨x,xs,xy⟩ := (law y).mp yt
        obtain ⟨i,iw,ix⟩ := fo x xs
        exact ⟨i,iw,(rd i y).mpr ⟨iw,x,xs,ix,xy⟩⟩⟩

theorem gh_od_fine_bounded_powerset {w R θ γ Q : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (gt : M.mem γ θ) (pow : M.IsPowerSetOf Q γ) :
    ∃ E V, Od_d E ∧ Od_d V ∧ GhFineCountable Z w Q E V := by
  have fchart : ∃ F, Od_d F ∧
      (∀ x i j, Rd_entry_d (M:=M) x i F → Rd_entry_d x j F → i = j) ∧
      ∀ i, M.mem i γ → ∃ x, M.mem x R ∧ Rd_entry_d x i F := by
    by_cases ne : ∃ i, M.mem i γ
    · obtain ⟨F,of,fn,onto⟩ := zero γ gt ne
      exact ⟨F,of,fn.1.2,onto⟩
    · exact ⟨γ,od_ordinal_l Z (th.1.mem gt),fun _ _ _ ⟨p,_,hp⟩ _ => (ne ⟨p,hp⟩).elim,
        fun i ig => (ne ⟨i,ig⟩).elim⟩
  obtain ⟨F,of,fn,onto⟩ := fchart
  obtain ⟨G,og,gf,go⟩ := gh_od_subset_surjection Z real ad (th.1.mem gt) fn onto of pow
  exact gh_od_fine_of_od_surjection Z real ad dc
    (gh_power_od Z (od_ordinal_l Z (th.1.mem gt)) pow) og gf go

/- The CK 3.5 native model and fine measure on its bounded powerset
are now simultaneously available whenever the hard theta-zero input
is supplied by the existing branch theorem. -/
theorem gh_bounded_generator_fine_measure {w R θ A S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (pkt : GhBoundedInfinityBorel Z R θ A) :
    ∃ γ Q T E V, M.mem γ θ ∧ M.IsPowerSetOf Q γ ∧
      (∃ _s : Seed (M:=M) Q Q T, ∀ y, La_d T y) ∧
      Od_d E ∧ Od_d V ∧ GhFineCountable Z w Q E V := by
  obtain ⟨γ,Q,T,gt,pow,gen⟩ := gh_bounded_generator_powerset Z real th ar seed all pkt
  obtain ⟨E,V,oe,ov,μ⟩ := gh_od_fine_bounded_powerset Z real ad dc th zero gt pow
  exact ⟨γ,Q,T,E,V,gt,pow,gen,oe,ov,μ⟩

#print axioms gh_bounded_generator_fine_measure
#print axioms gh_od_fine_of_od_surjection
#print axioms gh_od_fine_bounded_powerset
end UltimateL.Intro.RankMarker
