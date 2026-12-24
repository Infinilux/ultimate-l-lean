import UltimateL_WoodinGHGuardRelation
import UltimateL_WoodinGHConeOD
import UltimateL_WoodinGHCodingDerivation

/-! Ordinal-definable coding onto bounded powersets. The actual
Moschovakis chart is the least predecessor-closed graph, not an arbitrary
fixed point of its recursion. This matters for ordinal-definability of
the pushed fine measure. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem gh_od_four_tags {w R : M.Domain} (real : Baire_d J w R) :
    ∃ a b t u, GhTags (M:=M) R a b t u ∧ Od_d a ∧ Od_d b ∧ Od_d t ∧ Od_d u := by
  let W := ZFC.models_zf_l (hod_zfc Z)
  let e := ghHodIncl Z
  let I := kp_pair_l (ZF.modelsKP W)
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  obtain ⟨S,pow⟩ := ZF.exists_functionSpace W I v v
  have rH : Baire_d I v S := ⟨vw,pow⟩
  obtain ⟨a,b,t,u,tags⟩ := gh_tags W rH
  have eq : e.map v = w := (image_omega_kp_l e.map e.inj e.full W K vw).eq_l Z.1 real.1
  have up (x : (hod_model_l Z).Domain) (hx : (hod_model_l Z).mem x S) : M.mem (e.map x) R := by
    apply (real.2 _).mpr
    simpa only [eq] using KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full ((rH.2 x).mp hx)
  have ne {x y} (h : x ≠ y) : e.map x ≠ e.map y := fun p => h (e.inj p)
  exact ⟨e.map a,e.map b,e.map t,e.map u,
    ⟨up a tags.ar,up b tags.br,up t tags.tr,up u tags.ur,
      ne tags.ab,ne tags.at',ne tags.au,ne tags.bt,ne tags.bu,ne tags.tu⟩,
    hod_od_l a.property,hod_od_l b.property,hod_od_l t.property,hod_od_l u.property⟩

set_predicate GhODAccept / ghODAccept_m (w R θ F P a b t u p y) in M using Z :=
  ⟪∀ X, (∀ r ∈ R, GhEmit(w,R,a,r,y) → r ∈ X) →
    (∀ r ∈ R, ∀ q ∈ R, GhGo(w,R,θ,F,P,a,b,t,u,r,q) → q ∈ X → r ∈ X) → p ∈ X⟫

set_option maxHeartbeats 1800000 in
private theorem gh_od_programs {w R θ F P a b t u : M.Domain} (real : Baire_d J w R)
    (od : M.IsOrdinal θ) (fOD : Od_d F) (pOD : Od_d P)
    (aOD : Od_d a) (bOD : Od_d b) (tOD : Od_d t) (uOD : Od_d u) :
    ∃ U, Od_d U ∧ GhPrograms Z w R θ F P a b t u U := by
  let φ : BinarySchema 9 := ⟨closedₛ ghODAccept_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest⟩
  let ρ : Env M 9 := ⟨fun i => [w,R,θ,F,P,a,b,t,u].get i,fun _ => w⟩
  obtain ⟨U,ou,read⟩ := gh_od_relation Z φ real.1 ρ (fun p y => GhODAccept Z w R θ F P a b t u p y)
    (by intro p y; simp only [φ,schema_eval,ghODAccept_sat_l Z Z.1]; rfl)
    (gh_baire_od Z real)
    (Fin.cases (od_ordinal_l Z (real.1.isOrdinal K)) (Fin.cases (gh_baire_od Z real)
      (Fin.cases (od_ordinal_l Z od) (Fin.cases fOD (Fin.cases pOD (Fin.cases aOD
        (Fin.cases bOD (Fin.cases tOD (Fin.cases uOD (fun i => i.elim0))))))))))
  have introRow p y (pr : M.mem p R) (yr : M.mem y R)
      (h : GhEmit Z w R a p y ∨ ∃ q, M.mem q R ∧ GhGo Z w R θ F P a b t u p q ∧ Rd_entry_d q y U) :
      Rd_entry_d p y U := by
    refine (read p y).mpr ⟨pr,yr,fun X base prev => ?_⟩
    rcases h with py|⟨q,qr,pq,qy⟩
    · exact base p pr py
    · exact prev p pr q qr pq (((read q y).mp qy).2.2 X base prev)
  refine ⟨U,ou,fun p y pr yr => ⟨?_,introRow p y pr yr⟩⟩
  intro py
  obtainₛ X,x := ⟪r ∈ R | GhEmit(w,R,a,r,y) ∨
    ∃ q ∈ R, GhGo(w,R,θ,F,P,a,b,t,u,r,q) ∧ rd_entry0_sat_l(q,y,U)⟫
  refine ((x p).mp (((read p y).mp py).2.2 X
    (fun r rr h => (x r).mpr ⟨rr,.inl h⟩) ?_)).2
  intro r rr q qr rq qx
  exact (x r).mpr ⟨rr,.inr ⟨q,qr,rq,introRow q y qr yr ((x q).mp qx).2⟩⟩

theorem gh_od_moschovakis {w R θ F : M.Domain} (real : Baire_d J w R)
    (ord : M.IsOrdinal θ) (fo : Od_d F)
    (fn : ∀ x i j, Rd_entry_d (M:=M) x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F) (ad : AD_d J) :
    ∃ U, Od_d U ∧ ∀ A, (∀ i, M.mem i θ → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) →
      GhCoverGoal (M:=M) R θ F U A := by
  obtain ⟨P,resp,po⟩ := gh_od_responses Z real
  obtain ⟨a,b,t,u,tags,oa,ob,ot,ou⟩ := gh_od_four_tags Z real
  obtain ⟨U,odU,prog⟩ := gh_od_programs Z real ord fo po oa ob ot ou
  have ops := gh_program_ops Z real tags resp prog ord fn surj
  exact ⟨U,odU,fun _ hit => gh_cover_of_ops Z real ord ops hit ad⟩

#print axioms gh_od_moschovakis


set_predicate GhODUnion / ghODUnion_m (X Y U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ X ∨ x ∈ Y⟫
set_predicate GhChoiceRankOD / ghChoiceRankOD_m (w R F r i) in M using Z :=
  ⟪∃ x ∈ R, ∃ y ∈ R, GhSplit(w,r,x,y) ∧ rd_entry0_sat_l(x,i,F)⟫

section
variable {ω R θ F U A : M.Domain} (real : Baire_d J ω R)
variable (ad : AD_d J) (ord : M.IsOrdinal θ)
    (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F)
    (fo : Od_d F)

include real ad ord fn surj fo in
theorem gh_od_coding_choices :
    ∃ U, Od_d U ∧ ∀ A, (∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧
      ∃ y, M.mem y R ∧ Rd_entry_d x y A) →
      ∃ p, M.mem p R ∧
        (∀ x y, M.mem x R → M.mem y R → GhChoiceRow Z ω R U p x y → Rd_entry_d x y A) ∧
        ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧
          ∃ y, M.mem y R ∧ GhChoiceRow Z ω R U p x y := by
  obtainₛ W,w := ⟪R ∪ θ⟫
  let ψ : UnarySchema 2 := ⟨closedₛ ghODUnion_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [R,θ].get i,fun _ => ω⟩
  have ow : Od_d W := by
    apply gh_od_from_parameters Z real.1 ψ ρ
      (Fin.cases (gh_baire_od Z real) (Fin.cases (od_ordinal_l Z ord) (fun i => i.elim0)))
    intro X
    have law : ψ.denote ρ X ↔ GhODUnion (M:=M) R θ X := by
      simp only [ψ,schema_eval,ghODUnion_sat_l]
      rfl
    exact law.trans ⟨fun h => Z.1.eq_of_same_members X W fun z => (h z).trans (w z).symm,
      fun eq => eq.symm ▸ w⟩
  let τ : BinarySchema 3 := ⟨closedₛ ghChoiceRankOD_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let σ : Env M 3 := ⟨fun i => [ω,R,F].get i,fun _ => ω⟩
  obtain ⟨G,og,g⟩ := gh_od_relation Z τ real.1 σ (fun p i => GhChoiceRankOD Z ω R F p i)
    (by intro p i; simp only [τ,schema_eval,ghChoiceRankOD_sat_l Z Z.1]; rfl) ow
    (Fin.cases (od_ordinal_l Z (real.1.isOrdinal K)) (Fin.cases (gh_baire_od Z real)
      (Fin.cases fo (fun i => i.elim0))))
  have unique r i j (ri : Rd_entry_d r i G) (rj : Rd_entry_d r j G) : i = j := by
    obtain ⟨_,_,_,_,_,_,s,xi⟩ := (g r i).mp ri
    obtain ⟨_,_,_,_,_,_,t,xj⟩ := (g r j).mp rj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    exact fn _ _ _ xi xj
  have onto i (it : M.mem i θ) : ∃ r, M.mem r R ∧ Rd_entry_d r i G := by
    obtain ⟨x,xr,xi⟩ := surj i it
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr xr
    exact ⟨r,rr,(g r i).mpr ⟨(w r).mpr (.inl rr),(w i).mpr (.inr it),x,xr,x,xr,h,xi⟩⟩
  obtain ⟨U,ou,law⟩ := gh_od_moschovakis Z real ord og unique onto ad
  refine ⟨U,ou,fun A hit => ?_⟩
  obtainₛ B,b := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(ω,r,x,y) ∧ rd_entry0_sat_l(x,y,A)⟫
  have total i (it : M.mem i θ) : ∃ r, M.mem r R ∧ M.mem r B ∧ Rd_entry_d r i G := by
    obtain ⟨x,xr,xi,y,yr,xy⟩ := hit i it
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr yr
    exact ⟨r,rr,(b r).mpr ⟨rr,x,xr,y,yr,h,xy⟩,(g r i).mpr
      ⟨(w r).mpr (.inl rr),(w i).mpr (.inr it),x,xr,y,yr,h,xi⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := law B total
  refine ⟨p,pr,?_,?_⟩
  · rintro x y _ _ ⟨r,rr,h,rp⟩
    obtain ⟨_,_,_,_,_,k,xy⟩ := (b r).mp (safe r rr rp)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 h k
    exact xy
  · intro i it
    obtain ⟨r,rr,rp,ri⟩ := meets i it
    obtain ⟨_,_,x,xr,y,yr,h,xi⟩ := (g r i).mp ri
    exact ⟨x,xr,xi,y,yr,r,rr,h,rp⟩


include real ad ord fn surj fo in
theorem gh_od_subset_chart :
    ∃ V, Od_d V ∧ ∀ S, M.MemberSubset S θ → ∃ p, M.mem p R ∧ ∀ i, M.mem i θ →
      (M.mem i S ↔ ∃ x, M.mem x R ∧ Rd_entry_d p x V ∧ Rd_entry_d x i F) := by
  obtain ⟨U,ou,choice⟩ := gh_od_coding_choices Z real ad ord fn surj fo
  obtain ⟨a,b,_,_,tags,ao,_,_,_⟩ := gh_od_four_tags Z real
  let φ : BinarySchema 4 := ⟨closedₛ ghChoiceRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest (.bound 5)⟩
  let ρ : Env M 4 := ⟨fun i => [ω,R,U,a].get i,fun _ => ω⟩
  obtain ⟨V,ov,read⟩ := gh_od_relation Z φ real.1 ρ (fun p x => GhChoiceRow Z ω R U p x a)
    (by intro p x; simp only [φ,schema_eval,ghChoiceRow_sat_l Z Z.1]; rfl) (gh_baire_od Z real)
    (Fin.cases (od_ordinal_l Z (real.1.isOrdinal K)) (Fin.cases (gh_baire_od Z real)
      (Fin.cases ou (Fin.cases ao (fun i => i.elim0)))))
  refine ⟨V,ov,fun S _ => ?_⟩
  obtainₛ A,_ar,law := ⟪x,y ∈ R | ∃ i ∈ θ, rd_entry0_sat_l(x,i,F) ∧ (i ∈ S ↔ GhEqual(y,a))⟫ using J
  have hit i (it : M.mem i θ) : ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧
      ∃ y, M.mem y R ∧ Rd_entry_d x y A := by
    obtain ⟨x,xr,xi⟩ := surj i it
    refine ⟨x,xr,xi,?_⟩
    by_cases h : M.mem i S
    · exact ⟨a,tags.ar,(law x a).mpr ⟨xr,tags.ar,i,it,xi,iff_of_true h rfl⟩⟩
    · exact ⟨b,tags.br,(law x b).mpr ⟨xr,tags.br,i,it,xi,iff_of_false h (Ne.symm tags.ab)⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := choice A hit
  refine ⟨p,pr,fun i it => ⟨?_,?_⟩⟩
  · intro is'
    obtain ⟨x,xr,xi,y,yr,h⟩ := meets i it
    obtain ⟨_,_,j,_,xj,e⟩ := (law x y).mp (safe x y xr yr h)
    obtain rfl := fn x i j xi xj
    exact ⟨x,xr,(read p x).mpr ⟨pr,xr,e.mp is' ▸ h⟩,xi⟩
  · rintro ⟨x,xr,px,xi⟩
    obtain ⟨_,_,j,_,xj,e⟩ := (law x a).mp (safe x a xr tags.ar ((read p x).mp px).2.2)
    exact (fn x j i xj xi) ▸ e.mpr rfl

end

set_predicate GhODSubsetImage / ghODSubsetImage_m (w R η F V p S) in M :=
  ⟪∀ i, i ∈ S ↔ i ∈ η ∧ ∃ x ∈ R, rd_entry0_sat_l(p,x,V) ∧ rd_entry0_sat_l(x,i,F)⟫

theorem gh_od_subset_surjection {ω R η F P : M.Domain} (real : Baire_d J ω R) (ad : AD_d J)
    (ord : M.IsOrdinal η) (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)
    (fo : Od_d F) (pow : M.IsPowerSetOf P η) :
    ∃ G, Od_d G ∧ M.IsSetFunctionFromTo J G R P ∧ M.IsSetSurjectiveOnto J G R P := by
  obtain ⟨V,ov,chart⟩ := gh_od_subset_chart Z real ad ord fn surj fo
  let φ : BinarySchema 5 := ⟨closedₛ ghODSubsetImage_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [ω,R,η,F,V].get i,fun _ => ω⟩
  obtain ⟨Y,G,gf,og,read⟩ := gh_table Z φ real.1 ρ (fun p S => GhODSubsetImage (M:=M) ω R η F V p S)
    (by intro p S; simp only [φ,schema_eval,ghODSubsetImage_sat_l Z.1]; rfl)
    (gh_baire_od Z real)
    (Fin.cases (od_ordinal_l Z (real.1.isOrdinal K)) (Fin.cases (gh_baire_od Z real)
      (Fin.cases (od_ordinal_l Z ord) (Fin.cases fo (Fin.cases ov (fun i => i.elim0))))))
    (by intro p _; obtainₛ S,s := ⟪i ∈ η | ∃ x ∈ R, rd_entry0_sat_l(p,x,V) ∧ rd_entry0_sat_l(x,i,F)⟫;
        exact ⟨S,s⟩)
    (fun p _ S T s t => Z.1.eq_of_same_members S T fun i => (s i).trans (t i).symm)
  have gg := fn0_function_l K gf
  refine ⟨G,og,⟨gg.1,gg.2.1,fun p pr => ?_⟩,fun S sp => ?_⟩
  · obtain ⟨S,sy,ps⟩ := gf.2.1 p pr
    exact ⟨S,(pow S).mpr (fun i hi => (((read p S).mp ps).2 i).mp hi |>.1),ps⟩
  · have sub := (pow S).mp sp
    obtain ⟨p,pr,code⟩ := chart S sub
    exact ⟨p,pr,(read p S).mpr ⟨pr,fun i => ⟨fun h =>
      ⟨sub i h,(code i (sub i h)).mp h⟩,fun h => (code i h.1).mpr h.2⟩⟩⟩

#print axioms gh_od_coding_choices
#print axioms gh_od_subset_chart
#print axioms gh_od_subset_surjection
end UltimateL.Intro.RankMarker
