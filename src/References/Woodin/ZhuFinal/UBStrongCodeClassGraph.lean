import UBStrongCodeCountableChart
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

theorem vp_class_map {D F V U X Q : M.Domain}
    (filter : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (quo : RelQuotient U X Q) :
    ∃ π,M.IsSetFunctionFromTo J π X Q ∧
      (∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q) ∧
      M.IsSetSurjectiveOnto J π X Q := by
  -- Keep the existing public parameter for compatibility.
  have _ := filter
  have _ := secs
  let φ : BinarySchema 2 := ⟨closedₛ relClass_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[U,X].get i,fun _=>U⟩
  have read f q : φ.denote ρ f q ↔ RelClass U X f q := by
    simp only [φ,schema_eval,relClass_sat_l Z.1]; rfl
  obtain ⟨π,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ
    (source:=X) (target:=Q)
    (fun f _=>(relative_class_exists Z U X f).imp fun q h=>(read f q).mpr h)
    (fun f _ q r fq fr=>Z.1.eq_of_same_members _ _ fun g=>
      (((read f q).mp fq) g).trans ((((read f r).mp fr) g).symm))
    (fun f q fx fq=>(quo q).mpr ⟨f,fx,(read f q).mp fq⟩)
  have law' f q : Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q :=
    (law f q).trans (and_congr_right fun _=>read f q)
  refine ⟨π,fn,law',fun q qq=>?_⟩
  obtain ⟨f,fx,fq⟩ := (quo q).mp qq
  exact ⟨f,fx,(law' f q).mpr ⟨fx,fq⟩⟩

include Z in
theorem vp_class_map_eq {D F V U X Q π f g q r : M.Domain}
    (filter : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (law : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (fq : Rd_entry_d f q π) (gr : Rd_entry_d g r π) :
    q=r ↔ RelEq U f g := by
  -- Keep the existing public parameter for compatibility.
  have _ := Q
  obtain ⟨fx,cf⟩ := (law f q).mp fq
  obtain ⟨gx,cg⟩ := (law g r).mp gr
  exact ⟨fun eq => (cf g).mp (eq.symm ▸ class_contains Z filter secs gx cg) |>.2,
    relative_class_mod_eq Z filter secs fx gx cf cg⟩

theorem vp_eq_truth_set {D U V f g : M.Domain} (ultra : Maximal_d (ℳ:=M) D U)
    (ff : M.IsSetFunctionFromTo J f D V) (gg : M.IsSetFunctionFromTo J g D V)
    (A : M.Domain)
    (law : ∀ d,M.mem d A ↔ M.mem d D ∧ ∃ i j,Rd_entry_d d i f ∧ Rd_entry_d d j g ∧
      (i=j ↔ RelEq U f g)) : M.mem A U := by
  by_cases yes : RelEq U f g
  · obtain ⟨B,bu,hit⟩ := yes
    exact ultra.1.2.2.1 B A bu
      (fun d db=>by
        obtain ⟨v,dv,gv⟩ := hit d db
        exact (law d).mpr ⟨ultra.1.1 B bu d db,v,v,dv,gv,⟨fun _=>⟨B,bu,hit⟩,fun _=>rfl⟩⟩)
      (fun d da=>((law d).mp da).1)
  · obtainₛ E,e := ⟪d ∈ D | ∃ i,rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(d,i,g)⟫
    obtainₛ C,c := ⟪d ∈ D | d ∉ E⟫
    obtainₛ P,pow := ⟪𝒫(D)⟫
    rcases maximal_decides_d K pow ultra (fun d de=>((e d).mp de).1) c with eu|cu
    · exact (yes ⟨E,eu,fun d de=>((e d).mp de).2⟩).elim
    · exact ultra.1.2.2.1 C A cu (fun d dc=>by
        obtain ⟨dd,no⟩ := (c d).mp dc
        obtain ⟨i,_,di⟩ := ff.2.2 d dd
        obtain ⟨j,_,dj⟩ := gg.2.2 d dd
        exact (law d).mpr ⟨dd,i,j,di,dj,⟨fun eq=>(no ((e d).mpr ⟨dd,i,di,eq.symm ▸ dj⟩)).elim,
          fun h=>(yes h).elim⟩⟩)
        (fun d da=>((law d).mp da).1)

#print axioms vp_class_map
#print axioms vp_class_map_eq
#print axioms vp_eq_truth_set
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
