import UltimateL_WoodinSteelNamedSharpCapture
import YesMetaZFC.Model.SetTheory.EM.CollapseRelativeLayer
/-! Set-level elementary-hull condensation for the literal C,R.  The hull
need only contain the named parameter and the real generators.  Coverage of
sets of reals in the entire proper-class L(C,R) is a conclusion. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate SharpPairSeed / sharpPairSeed_m (A R S) in M :=
  ⟪∃ p, pair_sat_l(p,A,R) ∧ tc_sat_l(p,S)⟫

include Z in
private theorem ambient_seed {X : M.Domain} (tr : M.TransitiveSet X)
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

private theorem fixed_preimage {H X k R : M.Domain} (tr : M.TransitiveSet H)
    (kf : M.IsSetInjectionFromTo I k H X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (fixed : ∀ r, M.mem r R → Rd_entry_d r r k)
    {a C : M.Domain} (ac : Rd_entry_d a C k) (cr : M.MemberSubset C R) : a=C := by
  apply Z.1.eq_of_same_members
  intro y
  constructor
  · intro ya
    obtain ⟨v,_,yv⟩ := kf.1.2.2 y (tr a (kf.1.input_mem_of_pairMember ac) y ya)
    have vc := (km y a v C yv ac).mp ya
    have e := kf.2 y v v yv (fixed v (cr v vc))
    exact e.symm ▸ vc
  · intro yc
    exact (km y a y C (fixed y (cr y yc)) ac).mpr yc

set_option maxHeartbeats 1800000 in
theorem named_chart_fixes_seed {H X k w R C S : M.Domain}
    (trH : M.TransitiveSet H) (trX : M.TransitiveSet X)
    {nh : Nonempty {v // M.mem v H}} {nx : Nonempty {v // M.mem v X}}
    (zH : (rt_model_l H nh).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetInjectionFromTo I k H X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l H nh) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (real : Baire_d I w R) (standard : Omega_std_d w)
    (wx : M.mem w X) (rx : M.mem R X)
    (inner : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,wx⟩ : (rt_model_l X nx).Domain) ⟨R,rx⟩)
    (reals : ∀ r, M.mem r R → ∃ a, Rd_entry_d a r k) (param : ∃ a, Rd_entry_d a C k)
    (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S) :
    Rd_entry_d S S k ∧ Rd_entry_d C C k ∧ Rd_entry_d R R k ∧ ∀ r, M.mem r R → Rd_entry_d r r k := by
  obtain ⟨U,tc⟩ := ZF.tc_exists_l I Z R
  have fixed := er_real_seed_l Z tc real.1 (fun r hr => fn0_of_function_l (ZF.modelsKP Z) ((real.2 r).mp hr))
    trX trH wx rx zX inner kf km elem standard reals
  have rr := fixed.2 R tc.2.1
  have freal r (h : M.mem r R) := fixed.2 r (tc.1 R tc.2.1 r h)
  obtain ⟨a,ac⟩ := param
  obtain rfl := fixed_preimage Z trH kf km freal ac cr
  let LH := rt_model_l H nh
  let LX := rt_model_l X nx
  let ch : LH.Domain := ⟨a,kf.1.input_mem_of_pairMember ac⟩
  let rh : LH.Domain := ⟨R,kf.1.input_mem_of_pairMember rr⟩
  let cx : LX.Domain := ⟨a,kf.1.output_mem_of_pairMember ac⟩
  let rX : LX.Domain := ⟨R,rx⟩
  obtain ⟨v,sv⟩ := seed_exists zH ch rh
  obtain ⟨u,ux,vu⟩ := kf.1.2.2 v.val v.property
  let uX : LX.Domain := ⟨u,ux⟩
  let ξ : Env LH 3 := ⟨fun i => [ch,rh,v].get i,fun _ => ch⟩
  let τ : Env LX 3 := ⟨fun i => [cx,rX,uX].get i,fun _ => cx⟩
  have link (i : Fin 3) : Rd_entry_d (ξ.bound i).val (τ.bound i).val k := by
    rcases i with ⟨i,hi⟩
    match i,hi with
    | 0,_ => exact ac
    | 1,_ => exact rr
    | 2,_ => exact vu
  have su : Seed (M:=LX) cx rX uX :=
    (sharpPairSeed_sat_l zX.1 τ (.bound 0) (.bound 1) (.bound 2)).mp
      ((elem _ (sharpPairSeed_m_freeClosed _ _ _ rfl rfl rfl) ξ τ link).mp
        ((sharpPairSeed_sat_l zH.1 ξ (.bound 0) (.bound 1) (.bound 2)).mpr sv))
  have ev : v.val = S := Seed.unique Z (ambient_seed Z trH zH sv) s
  have eu : u = S := Seed.unique Z (ambient_seed Z trX zX su) s
  rw [ev,eu] at vu
  exact ⟨vu,ac,rr,freal⟩

set_option maxHeartbeats 2400000 in
theorem named_chart_captures_all (CM : M.Models ZFC) {H X k w R C S μ κ h e : M.Domain}
    (trH : M.TransitiveSet H) (trX : M.TransitiveSet X)
    {nh : Nonempty {v // M.mem v H}} {nx : Nonempty {v // M.mem v X}}
    (zH : (rt_model_l H nh).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetInjectionFromTo I k H X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l H nh) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (real : Baire_d I w R) (standard : Omega_std_d w)
    (wx : M.mem w X) (rx : M.mem R X)
    (inner : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,wx⟩ : (rt_model_l X nx).Domain) ⟨R,rx⟩)
    (reals : ∀ r, M.mem r R → ∃ a, Rd_entry_d a r k) (param : ∃ a, Rd_entry_d a C k)
    (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S)

    (inf : M.IsInfiniteCardinal I w μ) (small : M.CardinalLessOrEqual I R μ)
    (card : M.IsCardinal I κ) (μκ : M.mem μ κ)
    (VeqL : ∀ s' : (rt_model_l X nx).Domain, s'.val = S → ∀ x, La_d s' x)
    (cutX : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (en : M.IsSetFunctionFromTo I e κ h) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (sub : M.MemberSubset h κ) (cover : ∀ a, M.mem a h → ∃ b, Rd_entry_d b a k) :
    Relative.Ja_value_d S κ H ∧ ∀ {A}, M.MemberSubset A R → La_d S A → Rd_entry_d A A k := by
  obtain ⟨ss,_,rr,fr⟩ := named_chart_fixes_seed Z trH trX zH zX kf km elem real standard wx rx inner reals param cr s
  obtain ⟨α,oa,cut,lev⟩ := er_relative_cut_l Z trH zH zX kf.1 elem ss (VeqL _ rfl)
  have ord a x := er_ordinal_l Z trH trX kf.1 elem (a:=a) (x:=x)
  have eq := er_height_l Z kf km ord card.1 oa cut cutX en inc sub cover
  subst α
  refine ⟨lev,?_⟩
  intro A ar con
  have ah := named_real_set_captured CM real inf small cr s card μκ lev ar con
  obtain ⟨x,hx,ax⟩ := kf.1.2.2 A ah
  let φ := Formula.subset (.bound (0 : Fin 2)) (.bound 1)
  let ξ : Env (rt_model_l H nh) 2 :=
    ⟨Fin.cases ⟨A,ah⟩ (fun _ => ⟨R,kf.1.input_mem_of_pairMember rr⟩),fun _ => ⟨A,ah⟩⟩
  let η : Env (rt_model_l X nx) 2 :=
    ⟨Fin.cases ⟨x,hx⟩ (fun _ => ⟨R,rx⟩),fun _ => ⟨x,hx⟩⟩
  have test := elem φ (by simp [φ,Formula.subset,Definitional.Formula.FreeClosed]) ξ η (Fin.cases ax (fun _ => rr))
  have left := (rt_model_delta_l trH nh (φ:=φ) (.atom ..) ξ).trans
    (Formula.satisfies_subset_iff _ (.bound 0) (.bound 1))
  have right := (rt_model_delta_l trX nx (φ:=φ) (.atom ..) η).trans
    (Formula.satisfies_subset_iff _ (.bound 0) (.bound 1))
  have xr : M.MemberSubset x R := right.mp (test.mp (left.mpr ar))
  obtain rfl := fixed_preimage Z trH kf km fr ax xr
  exact ax

set_option maxHeartbeats 2400000 in
theorem named_chart_dominates_lcr (CM : M.Models ZFC) {H X k w R C S μ κ h e c L J D Cw Sw T Dw G Cf P Sf B Tf U Ff : M.Domain}
    (trH : M.TransitiveSet H) (trX : M.TransitiveSet X)
    {nh : Nonempty {v // M.mem v H}} {nx : Nonempty {v // M.mem v X}}
    (zH : (rt_model_l H nh).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetInjectionFromTo I k H X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l H nh) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (real : Baire_d I w R) (standard : Omega_std_d w)
    (wx : M.mem w X) (rx : M.mem R X)
    (inner : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,wx⟩ : (rt_model_l X nx).Domain) ⟨R,rx⟩)
    (reals : ∀ r, M.mem r R → ∃ a, Rd_entry_d a r k) (param : ∃ a, Rd_entry_d a C k)
    (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S)

    (inf : M.IsInfiniteCardinal I w μ) (small : M.CardinalLessOrEqual I R μ)
    (card : M.IsCardinal I κ) (μκ : M.mem μ κ)
    (VeqL : ∀ s' : (rt_model_l X nx).Domain, s'.val = S → ∀ x, La_d s' x)
    (cutX : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (en : M.IsSetFunctionFromTo I e κ h) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (sub : M.MemberSubset h κ) (cover : ∀ a, M.mem a h → ∃ b, Rd_entry_d b a k)

    (src : Smem_d I c X L)
    (weak : Wsk_d I w c X C Cw Sw T Dw G)
    (family : Mc_family_d (ZF.modelsKP Z) w κ c X R C Cf P Sf B Tf J U Ff)
    (bp : Bp_set_d I w c X R C h J D) (ind : Mc_indiscernible_d I w c X R C h)
    (terms : ∀ a x, Rd_entry_d a x k → ∃ t : Bp_term_m I w R κ T,
      Bp_supported_d I h t ∧ Wt_eval_d I G bp_seed_l (St_realize_m I t) x) :
    ∃ V F o one Y, V_d I w V ∧ M.IsSetInjectionFromTo I F V w ∧ Num_d 0 o ∧ Num_d 1 one ∧
      (∀ y, M.mem y Y ↔ M.mem y R ∧ SharpRow Z w R o one F D y) ∧
      ∀ {A}, M.MemberSubset A R → La_d S A → Reduces (M:=M) w R A Y := by
  obtain ⟨_,fixed⟩ := named_chart_captures_all Z CM trH trX zH zX kf km elem real standard wx rx inner
    reals param cr s inf small card μκ VeqL cutX en inc sub cover
  have ord : M.MemberSubset κ X := fun i hi => ((cutX i).mp hi).1
  have rr : M.MemberSubset R X := trX R rx
  obtain ⟨V,F,o,one,Y,rank,num,zero,h1,read,red⟩ := named_indiscernible_diagram CM real card.1
    src trX ord rr weak.point weak family bp ind
  refine ⟨V,F,o,one,Y,rank,num,zero,h1,read,?_⟩
  intro A ar con
  have ax := fixed ar con
  obtain ⟨t,ht,val⟩ := terms A A ax
  exact red (kf.1.output_mem_of_pairMember ax) t ht val

#print axioms named_chart_dominates_lcr
#print axioms named_chart_captures_all
#print axioms named_chart_fixes_seed
end UltimateL.Intro.RankMarker.SteelCaseTwo
