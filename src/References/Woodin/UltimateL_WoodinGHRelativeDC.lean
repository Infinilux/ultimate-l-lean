import UltimateL_WoodinGHRealDC
import UltimateL_WoodinGHRelativeCode
import UltimateL_WoodinRemark44RealHull
import YesMetaZFC.Model.SetTheory.Source.Elementary

/-! # Full dependent choice in the particular relative model

Restrict an arbitrary serial relation to a real-surjected elementary
substructure containing the given starting point. This uses the seed
chart of L(A,ℝ), in addition to agreement on the reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded
variable {ω R A S X T a : M.Domain}

theorem gh_serial_hull (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (ax : M.mem a X) (next : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ Rd_entry_d x y T) :
    ∃ N f, M.MemberSubset N X ∧ M.mem a N ∧ M.IsSetFunctionFromTo J f R N ∧
      M.IsSetSurjectiveOnto J f R N ∧ ∀ x, M.mem x N → ∃ y, M.mem y N ∧ Rd_entry_d x y T := by
  obtain ⟨F,fF,fO⟩ := seed_surjected_by_reals Z real sub seed
  obtainₛ L,lr,law := ⟪x, y ∈ X | rd_entry0_sat_l(x,y,T)⟫ using J
  obtain ⟨c,cx⟩ := J.total X L
  have model : Smdl_d J c X L :=
    ⟨cx,⟨a,ax⟩,lr.1,fun x y xy => ⟨((law x y).mp xy).1,((law x y).mp xy).2.1⟩⟩
  obtain ⟨C,codes⟩ := scode_exists_l J Z real.1
  obtain ⟨z,k,f,i,_,sz,_,_⟩ := source_compile_l J Z real.1 (.falsum : Formula 1 0)
    (by simp only [Definitional.Formula.FreeClosed])
  have cne : ∃ y, M.mem y C := ⟨z,(codes z).mpr ⟨k,f,i,sz⟩⟩
  obtainₛ U,hu := ⟪{a,a}⟫
  have au := (hu a).mpr (.inl rfl)
  obtain ⟨g,gf,read⟩ := fn0_constant_l K (A := R) au
  obtain ⟨b,br,_⟩ := UltimateL.Intro.Remark44.distinct Z real
  have single x (h : M.mem x U) : x = a := ((hu x).mp h).elim id id
  have onto : M.IsSetSurjectiveOnto J g R U := fun x hx => ⟨b,br,(read b x).mpr ⟨br,single x hx⟩⟩
  obtain ⟨N,d,Q,inc,⟨h,hf,ho⟩,ss,elem⟩ := real_elementary_hull_surj Z real seed.transitive fF fO
    model codes cne (fun x _ => all x) (fun x hx => (single x hx).symm ▸ ax) au
    ⟨g,fn0_function_l K gf,onto⟩
  refine ⟨N,h,ss.subset,inc a au,hf,ho,?_⟩
  intro x xn
  have xx := ss.subset x xn
  obtain ⟨y,yx,xy⟩ := next x xx
  let φ : UnarySchema 1 := {code := .mem 1 0}
  let ρ : Env (smdl_structure_l J (R := L) ss.source.2.1) 1 := ⟨fun _ => ⟨x,xx⟩,fun _ => ⟨x,xx⟩⟩
  let η : Env (smdl_structure_l J (R := Q) ss.target.2.1) 1 := ⟨fun _ => ⟨x,xn⟩,fun _ => ⟨x,xn⟩⟩
  have hit : φ.denote ρ ⟨y,yx⟩ := (law x y).mpr ⟨xx,yx,xy⟩
  obtain ⟨v,hv⟩ := selem_witness_l J Z real.1 ss elem φ ρ η (fun _ => rfl) ⟨_,hit⟩
  exact ⟨v.val,v.property,((law x v.val).mp hv).2.2⟩

theorem gh_dc_via_hulls {V : Structure.{0}} (C : V.Models ZFC) (e : FullMap M V)
    (real : Baire_d J ω R) (full : Baire_d (pairs C) (e.map ω) (e.map R))
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x) :
    Dc_d J ω := by
  intro X T a ax next
  obtain ⟨N,f,nx,an,ff,fo,serial⟩ := gh_serial_hull Z real sub seed all ax next
  obtain ⟨b,br,ba⟩ := fo a an
  obtainₛ P,pr,law := ⟪u, v ∈ R | ∃ x y, rd_entry0_sat_l(u,x,f) ∧ rd_entry0_sat_l(v,y,f) ∧
    rd_entry0_sat_l(x,y,T)⟫ using J
  have total u (ur : M.mem u R) : ∃ v, M.mem v R ∧ M.PairMember J u v P := by
    obtain ⟨x,xn,ux⟩ := ff.2.2 u ur
    obtain ⟨y,yn,xy⟩ := serial x xn
    obtain ⟨v,vr,vy⟩ := fo y yn
    exact ⟨v,vr,(law u v).mpr ⟨ur,vr,x,y,ux,vy,xy⟩⟩
  obtain ⟨g,gf,zero,step⟩ := gh_dc_of_full_reals Z C e real full (fun _ h => h) br total
  obtainₛ h,hf,read := ⟪f ∘ g⟫ via gf, ff
  refine ⟨h,hf.mono_target_l J nx,?_,?_⟩
  · intro z empty
    have zb := zero z empty
    exact (read z a).mpr ⟨gf.input_mem_of_pairMember zb,b,zb,ba⟩
  · intro i j x y suc ix jy
    obtain ⟨_,u,iu,ux⟩ := (read i x).mp ix
    obtain ⟨_,v,jv,vy⟩ := (read j y).mp jy
    obtain ⟨_,_,x',y',ux',vy',xy⟩ := (law u v).mp (step i j u v suc iu jv)
    obtain rfl := ff.1.2 u x x' ux ux'
    obtain rfl := ff.1.2 v y y' vy vy'
    exact xy

theorem gh_relative_dc {V : Structure.{0}} (C : V.Models ZFC)
    {ω R A S : V.Domain} (real : Baire_d (pairs C) ω R)
    (sub : V.MemberSubset A R) (t : Seed (M := V) A R S) :
    let D := ZFC.models_zf_l C
    let L := relativeModel D S
    let B := la_model_zf_l S D t.transitive
    ∀ w : L.Domain, L.IsOmega w → Dc_d (kp_pair_l (ZF.modelsKP B)) w := by
  intro D L B w hw
  have j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let U := t.real D
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨u,hu⟩ := Wadge.reflect_reals D B j (r := U) real
  have eu : u = w := hu.1.eq_l B.1 hw
  subst u
  have eq : ω = e.map w := real.1.eq_l D.1 (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) hw)
  have full : Baire_d (pairs C) (e.map w) (e.map U) := eq ▸ real
  obtain ⟨s,hs⟩ := seed_exists B a U
  apply gh_dc_via_hulls B C e (A := a) hu full (fun y hy => sub y.val hy) hs
  have eqs : s.val = S := (hs.image D B j).unique D t
  have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
  rw [id]
  exact la_model_all_l D t.transitive


universe u
section DCProof
variable {N : Structure.{u}} (W : N.Models ZF)

set_predicate GhDCSeed / ghDCSeed_m (S) bound in N
    using (kp_pair_l (ZF.modelsKP W)), W.1 :=
  ⟪∃ w R A p, baire_sat_l(w,R) ∧ A ⊆ R ∧ pair_sat_l(p,A,R) ∧ tc_sat_l(p,S)⟫

/-- In the original language, for every A ⊆ ℝ, L(A,ℝ) satisfies DC. -/
noncomputable def ghRelativeDCSentence : Sentence :=
  Sentence.ofFormula (.forallE (.imp ghDCSeed_m
    (rel jensenClass Axioms.dc_axiom.formula .newest Fin.elim0)))
    ⟨ghDCSeed_m_freeClosed,rel_sentence_closed jensenClass Axioms.dc_axiom⟩

theorem gh_relative_dc_iff : N.SatisfiesSentence ghRelativeDCSentence ↔
    ∀ w R A S, Baire_d (kp_pair_l (ZF.modelsKP W)) w R → N.MemberSubset A R →
      Seed (M := N) A R S → (relativeModel W S).SatisfiesSentence Axioms.dc_axiom := by
  rw [Structure.satisfiesSentence_iff]
  have read (f : FreeVarId → N.Domain) (S : N.Domain) (hs : N.TransitiveSet S) :=
    (jensen_class W hs).sentence Axioms.dc_axiom ((⟨Fin.elim0,f⟩ : Env N 0).push S) .newest rfl
  constructor
  · rintro h w R A S real sub ⟨p,hp,ht⟩
    let f : FreeVarId → N.Domain := fun _ => S
    have step := (Formula.satisfies_forall_iff _ _).mp (h f) S
    exact (read f S ht.1).mp ((Formula.satisfies_imp_iff _ _ _).mp step
      ((GhDCSeed_sp_rule W ((⟨Fin.elim0,f⟩ : Env N 0).push S)).mpr ⟨w,R,A,p,real,sub,hp,ht⟩))
  · intro h f
    apply (Formula.satisfies_forall_iff _ _).mpr
    intro S
    apply (Formula.satisfies_imp_iff _ _ _).mpr
    intro hs
    obtain ⟨w,R,A,p,real,sub,hp,ht⟩ :=
      (GhDCSeed_sp_rule W ((⟨Fin.elim0,f⟩ : Env N 0).push S)).mp hs
    exact (read f S ht.1).mpr (h w R A S real sub ⟨p,hp,ht⟩)

theorem gh_relative_dc_derivation : Derives ZFC ghRelativeDCSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  apply (gh_relative_dc_iff (ZFC.models_zf_l C)).mpr
  intro w R A S real sub t
  let B := la_model_zf_l S (ZFC.models_zf_l C) t.transitive
  exact (dc_axiom_sat_l (kp_pair_l (ZF.modelsKP B)) B.1).mpr (gh_relative_dc C real sub t)

theorem gh_relative_zfdc (C : N.Models ZFC) {w R A S : N.Domain}
    (real : Baire_d (pairs C) w R) (sub : N.MemberSubset A R) (t : Seed (M := N) A R S) :
    (relativeModel (ZFC.models_zf_l C) S).Models ZFDC := by
  let W := ZFC.models_zf_l C
  have B := la_model_zf_l S W t.transitive
  refine ⟨B.1,?_⟩
  intro s hs
  cases hs with
  | zf h => exact B.2 s h
  | dc =>
    exact (gh_relative_dc_iff W).mp (FirstOrderSemantics.sound_l C gh_relative_dc_derivation)
      w R A S real sub t
end DCProof

#print axioms gh_serial_hull
#print axioms gh_dc_via_hulls
#print axioms gh_relative_dc
#print axioms gh_relative_dc_iff
#print axioms gh_relative_dc_derivation
#print axioms gh_relative_zfdc
end UltimateL.Intro.RankMarker
