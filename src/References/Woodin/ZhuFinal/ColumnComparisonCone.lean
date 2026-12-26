import ColumnHCSubsetCover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate CountedSubsets / countedSubsets_m (w S T x) in M using Z.1,K,J :=
  ⟪∃ A E,RelLe(T,A,x) ∧ RelLe(T,E,x) ∧ Fn0_d(w,A,E) ∧ Formula.satisfies_isSurjectiveOnto_iff(E,w,A) ∧
      ∀ a,a ⊆ w → RelLe(S,a,x) → a ∈ A⟫
set_predicate RelativeIncl / relativeIncl_m (R S T x) in M using Z.1,K :=
  ⟪∀ z ∈ R,RelLe(S,z,x) → RelLe(T,z,x)⟫

include Z in
theorem counted_subsets_capture_reals {w R S T x : M.Domain}
    (real : Baire_d J w R) (cnt : CountedSubsets Z w S T x) :
    RelativeIncl (M:=M) R S T x := by
  obtain ⟨U,su⟩ := seed_exists Z S x
  obtain ⟨V,tv⟩ := seed_exists Z T x
  let W := relativeModel Z U
  let Q := relativeModel Z V
  let TW := la_model_zf_l U Z su.transitive
  let VQ := la_model_zf_l V Z tv.transitive
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z su.transitive).inj,(la_inner_l Z su.transitive).full⟩
  let j : FullMap Q M := ⟨Subtype.val,(la_inner_l Z tv.transitive).inj,(la_inner_l Z tv.transitive).full⟩
  let w0 : W.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive (real.1.isOrdinal K)⟩
  let v : Q.Domain := ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩
  have ww : W.IsOmega w0 := la_omega_l U Z su.transitive real.1
  have vv : Q.IsOmega v := la_omega_l V Z tv.transitive real.1
  obtain ⟨A,E,al,el,ef,eo,cover⟩ := cnt
  let A' : Q.Domain := ⟨A,(rel_le_seed Z tv).mp al⟩
  have cv a (asub : W.MemberSubset a w0) : M.mem (e.map a) (j.map A') :=
    cover a.val ((image_subset_iff_l e.map e.inj e.full).mpr asub) ((rel_le_seed Z su).mpr a.property)
  obtain ⟨o,oe',ow'⟩ := vv.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l VQ vv
  intro z zr rz
  let z' : W.Domain := ⟨z,(rel_le_seed Z su).mp rz⟩
  have zf := (rq_fn_image_l TW Z e.map e.inj e.full w0 w0 z').mpr (fn0_of_function_l K ((real.2 z).mp zr))
  obtain ⟨a,b,y,_,_,_,_,ye⟩ := hc_via_subset_cover TW VQ Z e j ww vv oe' idx cv (actual_real_hc_zf TW ww zf)
  have ye' : y.val=z := ye
  exact (rel_le_seed Z tv).mpr (ye' ▸ y.property)

include Z in
theorem rel_base_mono {o S x y : M.Domain} (empty : ∀ z,¬ M.mem z o) (le : RelLe (M:=M) o x y) : RelLe (M:=M) S x y := by
  obtain ⟨U,u⟩ := seed_exists Z o y
  obtain ⟨V,v⟩ := seed_exists Z S y
  exact (rel_le_seed Z v).mpr (seed_mono_both Z u
    (la_ordinal_l V (ZF.models_kpi_l Z) v.transitive (Structure.IsOrdinal.of_no_members empty))
    (v.contains_right Z) v.transitive ((rel_le_seed Z u).mp le))

include Z in
theorem counted_subsets_cone {w R o S T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (empty : ∀ z,¬ M.mem z o) (sord : ∀ a,M.mem a S → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R T S x) :
    ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → CountedSubsets Z w S T x := by
  have eq {A x y : M.Domain} (xy : RelLe (M:=M) o x y) (yx : RelLe (M:=M) o y x) :
      ∀ u,RelLe (M:=M) A u x ↔ RelLe (M:=M) A u y := fun u=>⟨fun a=>rel_le_trans Z a (rel_base_mono Z empty xy),
        fun a=>rel_le_trans Z a (rel_base_mono Z empty yx)⟩
  obtainₛ C,cr := ⟪x ∈ R | RelativeIncl(R,T,S,x)⟫
  obtain ⟨d,dr,side⟩ := relative_cone_dichotomy Z (S:=o) real ad
    (fun a ac=>((cr a).mp ac).1) (fun x y xr yr xy yx=>by
      refine (cr x).trans ((and_congr (iff_of_true xr yr) ?_).trans (cr y).symm)
      exact ⟨fun inc u ur ut=>(eq xy yx u).mp (inc u ur ((eq xy yx u).mpr ut)),
        fun inc u ur ut=>(eq xy yx u).mpr (inc u ur ((eq xy yx u).mp ut))⟩)
  have neg : ∀ x,M.mem x R → RelLe (M:=M) o d x → ¬ RelativeIncl (M:=M) R T S x := by
    rcases side with yes|no'
    · exact (no ⟨d,dr,fun x xr dx=>((cr x).mp (yes x xr dx)).2⟩).elim
    · exact fun x xr dx i=>no' x xr dx ((cr x).mpr ⟨xr,i⟩)
  obtainₛ D,dd := ⟪x ∈ R | CountedSubsets(w,S,T,x)⟫
  have inv x y (xr : M.mem x R) (yr : M.mem y R)
      (xy : RelLe (M:=M) o x y) (yx : RelLe (M:=M) o y x) : M.mem x D ↔ M.mem y D := by
    have move a b (ab : RelLe (M:=M) o a b) (ba : RelLe (M:=M) o b a) (h : CountedSubsets Z w S T a) :
        CountedSubsets Z w S T b := by
      obtain ⟨A,E,al,el,ef,eo,cv⟩ := h
      exact ⟨A,E,(eq ab ba A).mp al,(eq ab ba E).mp el,ef,eo,fun x xw xl=>cv x xw ((eq ab ba x).mpr xl)⟩
    exact (dd x).trans ((and_congr (iff_of_true xr yr) ⟨move x y xy yx,move y x yx xy⟩).trans (dd y).symm)
  obtain ⟨c,cc,case'⟩ := relative_cone_dichotomy Z (S:=o) real ad (fun a aa=>((dd a).mp aa).1) inv
  refine ⟨c,cc,?_⟩
  rcases case' with yes|never
  · exact fun x xr cx=>((dd x).mp (yes x xr cx)).2
  · obtain ⟨x,xr,cx,dx⟩ := rel_le_canonical_pair Z (S:=o) real cc dr
    obtain ⟨z,zr,zt,zs⟩ : ∃ z,M.mem z R ∧ RelLe (M:=M) T z x ∧ ¬ RelLe (M:=M) S z x := by
      apply Classical.byContradiction
      intro h
      exact neg x xr dx (fun z zr zt=>Classical.byContradiction fun zs=>h ⟨z,zr,zt,zs⟩)
    obtain ⟨U,su⟩ := seed_exists Z S x
    obtain ⟨V,tv⟩ := seed_exists Z T x
    obtain ⟨y,U',V',A,E,yr,up,sy,ty,al,el,ef,eo,cv⟩ := local_missing_real_counted_subsets Z real ad dc sord xr zr su tv
      ((rel_le_seed Z tv).mp zt) (fun zs'=>zs ((rel_le_seed Z su).mpr zs'))
    obtain ⟨W,wy⟩ := seed_exists Z o y
    have xy := (rel_le_seed Z wy).mpr (up o W wy)
    have cy := rel_le_trans Z cx xy
    exact (never y yr cy ((dd y).mpr ⟨yr,A,E,(rel_le_seed Z ty).mpr al,(rel_le_seed Z ty).mpr el,
      fn0_of_function_l K ef,eo,fun a aw ax=>cv a ((rel_le_seed Z sy).mp ax) aw⟩)).elim

#print axioms counted_subsets_capture_reals
#print axioms counted_subsets_cone
end UltimateL.RouteCol
