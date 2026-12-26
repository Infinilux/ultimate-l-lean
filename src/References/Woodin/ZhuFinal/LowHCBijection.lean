import LowHCGeneratedMember
import UBRelativeSecondCardinal

namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 300000
attribute [local irreducible] lowConstructibleHC lowConstructibleMatrix

theorem hc_function_of_hc {w a b f : M.Domain} (hw:M.IsOmega w)
    (ac:Kh_counted_d w a) (bc:Kh_counted_d w b) (fn:M.IsSetFunctionFromTo J f a b) :
    Kh_counted_d w f := by
  obtain ⟨X,h,xt,ax,hf,hi⟩ := ac
  obtain ⟨Y,k,yt,by',kf,ki⟩ := bc
  obtain ⟨C,cu⟩ := KP.exists_unionOfTwo K X Y
  have ct : M.TransitiveSet C := fun u uc v vu =>
    (cu v).mpr (((cu u).mp uc).imp (fun ux=>xt u ux v vu) (fun uy=>yt u uy v vu))
  have cc := ZF.countable_union_two_l J Z hw
    ⟨h,fn0_function_l K hf,fun x y i xi yi=>hi x (hf.bound_l xi).1 y (hf.bound_l yi).1 i (hf.bound_l xi).2 xi yi⟩
    ⟨k,fn0_function_l K kf,fun x y i xi yi=>ki x (kf.bound_l xi).1 y (kf.bound_l yi).1 i (kf.bound_l xi).2 xi yi⟩ cu
  obtain ⟨D,dt,small,_,pairs⟩ := countable_pair_enclosure Z hw ct cc
  apply gh_counted_subset Z hw dt small
  intro p pf
  obtain ⟨i,j,ij⟩ := fn.1.1 p pf
  have hit : Rd_entry_d i j f := ⟨p,ij,pf⟩
  exact pairs p i j ((cu i).mpr (.inl (xt a ax i (fn.input_mem_of_pairMember hit))))
    ((cu j).mpr (.inr (yt b by' j (fn.output_mem_of_pairMember hit)))) ij

noncomputable def lowBijMatrix : Formula 1 4 :=
  sh_bijection_m .newest (.bound 2) (.bound 3)
theorem lowBijMatrix_closed : lowBijMatrix.FreeClosed :=
  sh_bijection_m_freeClosed _ _ _ rfl rfl rfl

noncomputable def genericEquinumerousHC (memberTest : Kh_form_m 2) : Kh_form_m 3 :=
  .existsE (.conj (kh_rename_m memberTest (fun i=>[1,0].get i))
    (Kh_form_m.of_formula_l lowBijMatrix lowBijMatrix_closed))

theorem genericEquinumerousHC_read {w z S a b : M.Domain} (hw:M.IsOmega w)
    (memberTest : Kh_form_m 2)
    (memberSpec : ∀ f,Kh_counted_d w f→
      (Kh_truth_d z (Kh_counted_d w) memberTest (fun i=>[S,f].get i) ↔ La_d S f))
    (sc:Kh_counted_d w S) (ac:Kh_counted_d w a) (bc:Kh_counted_d w b) :
    Kh_truth_d z (Kh_counted_d w) (genericEquinumerousHC memberTest) (fun i=>[S,a,b].get i) ↔
      ∃ f,La_d S f ∧ M.IsSetBijectionFromTo J f a b := by
  let v : Fin 3→M.Domain := fun i=>[S,a,b].get i
  have vh : ∀ i,Kh_counted_d w (v i) :=
    Fin.cases sc (Fin.cases ac (Fin.cases bc (fun i=>i.elim0)))
  change (∃ f,Kh_counted_d w f ∧
    Kh_truth_d z (Kh_counted_d w) (kh_rename_m memberTest (fun i=>[1,0].get i)) (Fin.cases f v) ∧
    Kh_truth_d z (Kh_counted_d w) (Kh_form_m.of_formula_l lowBijMatrix lowBijMatrix_closed) (Fin.cases f v)) ↔ _
  have loc f (fc:Kh_counted_d w f) :
      Kh_truth_d z (Kh_counted_d w) (kh_rename_m memberTest (fun i=>[1,0].get i)) (Fin.cases f v) ↔ La_d S f := by
    refine (kh_rename_truth_l memberTest (fun i=>[1,0].get i) (Fin.cases f v)).trans ?_
    have same : (Fin.cases f v) ∘ (fun i:Fin 2=>[1,0].get i) = (fun i:Fin 2=>[S,f].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
    rw [same]
    exact memberSpec f fc
  have bij f (fc:Kh_counted_d w f) :
      Kh_truth_d z (Kh_counted_d w) (Kh_form_m.of_formula_l lowBijMatrix lowBijMatrix_closed) (Fin.cases f v) ↔
      M.IsSetBijectionFromTo J f a b := by
    exact (kh_delta0_truth_l Z.1 z gh_hc_trans lowBijMatrix lowBijMatrix_closed
      (sh_bijection_delta_l ..) (Fin.cases f v) (Fin.cases fc vh) sc).trans
        (sh_bijection_sat_l K _ .newest (.bound 2) (.bound 3))
  exact ⟨fun ⟨f,fc,lf,bf⟩=>⟨f,(loc f fc).mp lf,(bij f fc).mp bf⟩,
    fun ⟨f,lf,bf⟩=>by
      have fc := hc_function_of_hc Z hw ac bc bf.1.1
      exact ⟨f,fc,(loc f fc).mpr lf,(bij f fc).mpr bf⟩⟩

noncomputable def lowEquinumerousHC : Kh_form_m 3 := genericEquinumerousHC lowConstructibleHC

theorem lowEquinumerousHC_read {w z S a b : M.Domain} (hw:M.IsOmega w) (dc:Dc_d J w)
    (st:M.TransitiveSet S) (sc:Kh_counted_d w S) (ac:Kh_counted_d w a) (bc:Kh_counted_d w b) :
    Kh_truth_d z (Kh_counted_d w) lowEquinumerousHC (fun i=>[S,a,b].get i) ↔
      ∃ f,La_d S f ∧ M.IsSetBijectionFromTo J f a b :=
  genericEquinumerousHC_read Z hw lowConstructibleHC
    (fun _ fc=>lowConstructibleHC_read Z hw dc st sc fc) sc ac bc

theorem relative_equinumerous_exact {S a b : M.Domain} (st:M.TransitiveSet S)
    (al:La_d S a) (bl:La_d S b) :
    let L:=relativeModel Z S
    let W:=la_model_zf_l S Z st
    L.Equinumerous (kp_pair_l (ZF.modelsKP W)) ⟨a,al⟩ ⟨b,bl⟩ ↔
      ∃ f,La_d S f ∧ M.IsSetBijectionFromTo J f a b := by
  intro L W
  let I:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap L M:=⟨Subtype.val,(la_inner_l Z st).inj,(la_inner_l Z st).full⟩
  let aa:L.Domain:=⟨a,al⟩
  let bb:L.Domain:=⟨b,bl⟩
  have read f : L.IsSetBijectionFromTo I f aa bb ↔ M.IsSetBijectionFromTo J f.val a b := by
    let ρ:Env L 3:=⟨fun i=>[f,aa,bb].get i,fun _=>aa⟩
    exact (sh_bijection_sat_l (ZF.modelsKP W) ρ .newest (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e.map e.inj e.full (sh_bijection_delta_l (.newest:Term 3) (.bound 1) (.bound 2)) ρ).trans
        (sh_bijection_sat_l K (image_env_l e.map ρ) .newest (.bound 1) (.bound 2)))
  exact ⟨fun ⟨f,bf⟩=>⟨f.val,f.property,(read f).mp bf⟩,
    fun ⟨f,fl,bf⟩=>⟨⟨f,fl⟩,(read ⟨f,fl⟩).mpr bf⟩⟩

#print axioms lowEquinumerousHC_read
#print axioms relative_equinumerous_exact
end UltimateL.RouteUniform
