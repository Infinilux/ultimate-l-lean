import UltimateL_WoodinSteelNamedSharpRealTerms
import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured
/-! In one ZFC comparison ground: produce the actual Jκ(TC({C,R})),
homogeneous indiscernibles, its blueprint, and term coverage from an actual
measurable above the size of the real carrier; C is any set of reals. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

structure MeasuredNamedChart (w R C S κ : M.Domain) where
  (X c L B h e J D Cw Sw T Dw G Cf P Sf Bf Tf U Ff : M.Domain)
  layer : Relative.Ja_value_d S κ X
  source : Smem_d I c X L
  trans : M.TransitiveSet X
  ords : M.MemberSubset κ X
  point : NamedBase (M:=M) C R B
  weak : Wsk_d I w c X B Cw Sw T Dw G
  family : Mc_family_d K w κ c X B B Cf P Sf Bf Tf J U Ff
  blueprint : Bp_set_d I w c X B B h J D
  ind : Mc_indiscernible_d I w c X B B h
  enum : M.IsSetBijectionFromTo I e κ h
  inc : M.IsIncreasingOrdinalSequence I e κ
  sub : M.MemberSubset h κ
  terms : ∀ {A}, M.MemberSubset A R → La_d S A → ∃ t : Bq_term_m I w B κ T h,
    Wt_eval_d I G bp_seed_l (St_realize_m I t.val) A

include CM in
private theorem seed_ambient {X : M.Domain} (tr : M.TransitiveSet X)
    {nx : Nonempty {v // M.mem v X}} (zX : (rt_model_l X nx).Models ZF)
    {a r s : (rt_model_l X nx).Domain} (hs : Seed (M:=rt_model_l X nx) a r s) :
    Seed (M:=M) a.val r.val s.val := by
  let e : (rt_model_l X nx).Domain → M.Domain := Subtype.val
  have full (x : (rt_model_l X nx).Domain) y : M.mem y (e x) ↔
      ∃ t : (rt_model_l X nx).Domain, (rt_model_l X nx).mem t x ∧ e t=y :=
    ⟨fun h => ⟨⟨y,tr _ x.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  obtain ⟨p,hp,tc⟩ := hs
  exact ⟨e p,image_pair_l e full hp,Tc_d.image_l (ZF.models_kpi_l zX) (ZF.models_kpi_l Z) e
    (fun _ _ eq => Subtype.ext eq) full tc⟩

set_option maxHeartbeats 4000000 in
theorem measurable_named_chart {w R C S κ μ : M.Domain} (real : Baire_d I w R)
    (std : Omega_std_d (M:=M) w) (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S)
    (meas : Measurable_d I κ) (inf : M.IsInfiniteCardinal I w μ) (small : M.CardinalLessOrEqual I R μ)
    (μκ : M.mem μ κ) : Nonempty (MeasuredNamedChart CM w R C S κ) := by
  have ok := meas.1.1
  obtain ⟨w',_,gw,wκ,_⟩ := meas.2
  obtain rfl := real.1.eq_l Z.1 gw
  have reg := meas.regular_l I Z
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z ok
  have wV := ZF.v_ordinal_mem_l I Z rank wκ
  have TV := v_transitive_l I rank
  have RV := ZF.v_function_space_mem_l I Z rank reg.isLimitOrdinal wV (fun _ h => h) real.2
  have CV := v_subset_mem_l I rank RV cr
  let nv : Nonempty {x // M.mem x V} := ⟨⟨w,wV⟩⟩
  obtain ⟨_,_,model,theory⟩ := zc_inaccessible_l CM real.1 wκ reg (meas.strong_limit_l I CM) rank
  have zV := ZFC.models_zf_l (theory.membership_l I Z real.1 model nv)
  obtain ⟨sV,seedV⟩ := seed_exists zV (⟨C,CV⟩ : (rt_model_l V nv).Domain) ⟨R,RV⟩
  have eS := Seed.unique Z (seed_ambient CM TV zV seedV) s
  have sv : M.mem S V := eS ▸ sV.property
  have cut a : M.mem a κ ↔ M.mem a V ∧ M.IsOrdinal a :=
    ⟨fun h => ⟨ZF.v_ordinal_mem_l I Z rank h,ok.mem h⟩,fun h => ZF.v_ordinal_height_l Z rank h.2 h.1⟩
  obtain ⟨X,lev⟩ := ja_value_exists_l S (ZF.models_kpi_l Z) κ
  obtain ⟨nx,zX,sX,ss,build⟩ := ja_level_zf_l Z TV nv zV ⟨S,sv⟩ s.transitive ok cut lev
  let N := rt_model_l X nx
  have into := (ja_level_class_l Z TV nv zV ⟨S,sv⟩ ok cut lev).1
  have ord := ja_ordinal_subset_l (ZF.models_kpi_l Z) s.transitive ok lev
  have cutX a : M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a :=
    ⟨fun h => ⟨ord a h,ok.mem h⟩,fun h => (cut a).mpr ⟨into a h.1,h.2⟩⟩
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) s.transitive lev
  obtain ⟨p,hp,tc⟩ := s
  have rx := ja_seed_l S (ZF.models_kpi_l Z) lev R (tc.1 p tc.2.1 R ((hp R).mpr (.inr rfl)))
  have cx := ja_seed_l S (ZF.models_kpi_l Z) lev C (tc.1 p tc.2.1 C ((hp C).mpr (.inl rfl)))
  let cw : N.Domain := ⟨w,ord w wκ⟩
  let r : N.Domain := ⟨R,rx⟩
  let a : N.Domain := ⟨C,cx⟩
  have space : Baire_d (kp_pair_l (ZF.modelsKP zX)) cw r := by
    refine ⟨rt_omega_l tr nx Z.1 cw real.1,fun f => ?_⟩
    let σ : Env N 2 := ⟨Fin.cases f (fun _ => cw),fun _ => cw⟩
    exact (real.2 f.val).trans ((rt_function_from_formula_l tr nx Z.1 (KP.exists_pair K)
      σ (.bound 0) (.bound 1) (.bound 1)).symm.trans (Formula.satisfies_isFunctionFromTo_iff
        (kp_pair_l (ZF.modelsKP zX)) zX.1 σ (.bound 0) (.bound 1) (.bound 1)))
  obtain ⟨u,base⟩ := seed_exists zX a r
  have eU : u.val = S := Seed.unique Z (seed_ambient CM tr zX base) ⟨p,hp,tc⟩
  have eqU : sX=u := Subtype.ext (ss.trans eU.symm)
  subst sX
  obtainₛ b₀,h₀ := ⟪r ∪ {a}⟫
  obtainₛ b,hb := ⟪b₀ ∪ {r}⟫
  have btest (y : N.Domain) : N.mem y b ↔ N.mem y r ∨ y=a ∨ y=r := by
    rw [hb,h₀]
    exact ⟨fun q => q.elim (fun t => t.elim Or.inl (fun k => .inr (.inl k))) (fun k => .inr (.inr k)),
      fun q => q.elim (fun h => .inl (.inl h)) (fun t => t.elim (fun h => .inl (.inr h)) Or.inr)⟩
  have bb : NamedBase (M:=M) C R b.val := by
    intro y
    constructor
    · intro h
      let t : N.Domain := ⟨y,tr b.val b.property y h⟩
      exact ((btest t).mp h).elim Or.inl (fun q => .inr (q.elim (fun eq => .inl (congrArg Subtype.val eq)) (fun eq => .inr (congrArg Subtype.val eq))))
    · rintro (yr|rfl|rfl)
      · exact (btest ⟨y,tr R rx y yr⟩).mpr (.inl yr)
      · exact (btest a).mpr (.inr (.inl rfl))
      · exact (btest r).mpr (.inr (.inr rfl))
  have ib₀ : ∀ y, M.mem y b₀.val ↔ M.mem y R ∨ y=C := by
    intro y
    constructor
    · intro h
      let t : N.Domain := ⟨y,tr _ b₀.property _ h⟩
      exact ((h₀ t).mp h).elim Or.inl (fun eq => .inr (congrArg Subtype.val eq))
    · rintro (yr|rfl)
      · exact (h₀ ⟨y,tr _ rx _ yr⟩).mpr (.inl yr)
      · exact (h₀ a).mpr (.inr rfl)
  have ib : ∀ y, M.mem y b.val ↔ M.mem y b₀.val ∨ y=R := by
    intro y
    rw [ib₀]
    exact (bb y).trans ⟨fun q => q.elim (fun h => .inl (.inl h)) (fun t => t.elim (fun h => .inl (.inr h)) Or.inr),
      fun q => q.elim (fun t => t.elim Or.inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h))⟩
  have bound := ZF.infinite_insert_l I Z real.1 inf (ZF.infinite_insert_l I Z real.1 inf small ib₀) ib
  obtain ⟨c,L,sm,mem⟩ := smdl_membership_l I Z ⟨b.val,b.property⟩
  let src : Smem_d I c X L := ⟨sm,mem⟩
  obtain ⟨U₀,h,e,Cf,P,Sf,Bf,Tf,J,U,Ff,D,measure,large,en,inc,ind,family,bp,_⟩ :=
    bp_measurable_ready_l (ZFC.models_zfdc_l CM) I real.1 meas μκ (c:=c) (X:=X) (u:=b.val) inf bound
  obtain ⟨Cw,Sw,T,Dw,G,weak⟩ := wsk_exists_l I Z real.1 c b.property
  have sub := measure.ultra.1.1 h large
  refine ⟨⟨X,c,L,b.val,h,e,J,D,Cw,Sw,T,Dw,G,Cf,P,Sf,Bf,Tf,U,Ff,lev,src,tr,ord,bb,weak,family,bp,ind,en,inc,sub,?_⟩⟩
  intro A ar con
  have sx : M.mem S X := eU ▸ u.property
  have eq : u=(⟨S,sx⟩ : N.Domain) := Subtype.ext eU
  exact named_em_chart_real_terms CM real std cr ⟨p,hp,tc⟩ inf small meas.1 μκ tr zX
    (ord w wκ) rx cx sx space (eq ▸ base) (eq ▸ build) cutX src bb weak family bp ind en.1.1 inc sub ar con

#print axioms measurable_named_chart
end UltimateL.Intro.RankMarker.SteelCaseTwo
