import UltimateL_WoodinReflectingMeasures
import UltimateL_SteelComparison
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite
import YesMetaZFC.SetTheory.Stationary.CountableTowerSeed
import YesMetaZFC.SetTheory.Stationary.SingleTowerHeight
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # The genuine countable seed of Woodin–Steel reflecting measures
The pointwise image of the small ground pool, not its full elementary
image, is countable in the countable stationary tower ultrapower.
No countability of the ground pool in the ground model is assumed.
-/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Maximality
universe u v
variable {M : Structure.{u}}

section Rank
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem complete_pool_rank {w δ V κ pool : M.Domain} (hw : M.IsOmega w)
    (wδ : M.mem w δ) (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (κδ : M.mem κ δ) (good : CompletePool (M := M) w κ pool) : M.mem pool V := by
  obtain ⟨S,words⟩ := ZF.fseq_space_exists_l I Z hw κ
  obtainₛ P,pow := ⟪𝒫(S)⟫
  obtainₛ B,box := ⟪𝒫(P)⟫
  have sV := ZF.v_fseq_mem_l I Z rank lim hw (ZF.v_ordinal_mem_l I Z rank wδ)
    (ZF.v_ordinal_mem_l I Z rank κδ) words
  apply v_subset_mem_l I rank (v_power_mem_l I rank lim (v_power_mem_l I rank lim sV pow) box)
  intro U hU
  obtain ⟨n,D,nw,ws,ul,_⟩ := (good U).mp hU
  exact (box U).mpr fun A AU => (pow A).mpr fun a aA =>
    (words a).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP Z) ((ws a).mp (ul.1.1 A AU a aA))⟩
end Rank

set_predicate ThereIsPath / thereIsPath_m (w L Q T x f) in M :=
  ⟪Fn0_d(w,w,x) ∧ Fn0_d(w,L,f) ∧ ∀ n ∈ w, ∃ s a b,
    Fn0_d(n,w,s) ∧ s ⊆ x ∧ Fn0_d(n,L,a) ∧ a ⊆ f ∧
    b ∈ T ∧ Fn0_d(n,Q,b) ∧ Td_zip_d(s,a,b)⟫

set_predicate Threaded / threaded_m (w κ N) in M :=
  ⟪∀ C E, Fn0_d(w,C,E) →
    (∀ n D, rd_entry0_sat_l(n,D,E) → ∃ U, rd_entry0_sat_l(n,U,N) ∧ D ∈ U) →
    ∃ b, Fn0_d(w,κ,b) ∧ ∀ n D, rd_entry0_sat_l(n,D,E) →
      ∃ r ∈ D, Fn0_d(n,κ,r) ∧ r ⊆ b⟫

set_predicate Coherent / coherent_m (κ N) in M :=
  ⟪∀ n m U V, rd_entry0_sat_l(n,U,N) → rd_entry0_sat_l(m,V,N) → n ⊆ m →
    ∃ X Y, Rq_words_d(n,κ,X) ∧ Rq_words_d(m,κ,Y) ∧
      ∀ D, D ⊆ X → ∃ E, (∀ y, y ∈ E ↔ y ∈ Y ∧ ∃ r ∈ D, r ⊆ y) ∧ (D ∈ U ↔ E ∈ V)⟫

set_predicate FixedHeight / fixedHeight_m (w L Q T κ Q₀ T₀ pool F) in M :=
  ⟪(∀ a U, rd_entry0_sat_l(a,U,F) → U ∈ pool) ∧
    (∀ a U V, rd_entry0_sat_l(a,U,F) → rd_entry0_sat_l(a,V,F) → Formula.satisfies_extensionalEq_iff_eq(U,V)) ∧
    ∀ x f, ThereIsPath(w,L,Q,T,x,f) →
      ∃ N, (Fn0_d(w,pool,N) ∧ (∀ n ∈ w, ∃ E, Td_section_test_d(w,κ,Q₀,T₀,x,N,n,E)) ∧
        Coherent(κ,N) ∧ Threaded(w,κ,N)) ∧ Selected(L,f,F,N)⟫

theorem fixedHeight_image {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {w L Q T κ Q₀ T₀ pool F : M.Domain}
    (h : FixedHeight (M := M) w L Q T κ Q₀ T₀ pool F) :
    FixedHeight (M := N) (j w) (j L) (j Q) (j T) (j κ) (j Q₀) (j T₀) (j pool) (j F) := by
  let r : Env M 9 := ⟨fun n => [w,L,Q,T,κ,Q₀,T₀,pool,F].get n,fun _ => w⟩
  let ν := image_env_l j r
  exact (fixedHeight_sat_l W.1 ν (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mp
    ((el _ (fixedHeight_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) r).mp
      ((fixedHeight_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
        (.bound 6) (.bound 7) (.bound 8)).mpr h))

set_predicate HasValue / hasValue_m (x F) in M :=
  ⟪∃ y, rd_entry0_sat_l(x,y,F)⟫

private theorem hasValue_image {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {x F : M.Domain} :
    HasValue (M := M) x F ↔ HasValue (M := N) (j x) (j F) := by
  let r : Env M 2 := ⟨fun n => [x,F].get n,fun _ => x⟩
  exact (hasValue_sat_l Z.1 r (.bound 0) (.bound 1)).symm.trans
    ((el _ (hasValue_m_freeClosed _ _ rfl rfl) r).trans
      (hasValue_sat_l W.1 (image_env_l j r) (.bound 0) (.bound 1)))

private theorem zip_image {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {s a b : M.Domain} (h : Td_zip_d s a b) :
    Td_zip_d (j s) (j a) (j b) := by
  let r : Env M 3 := ⟨fun n => [s,a,b].get n,fun _ => s⟩
  exact (td_zip_sat_l W.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (td_zip_m_freeClosed _ _ _ rfl rfl rfl) r).mp
      ((td_zip_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr h))

section Syntax
variable (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Absolute first-order statement of the ground reverse implication. -/
set_predicate CutSound / cutSound_m (w Q H T κ Q₀ T₀ pool) in M using Z, Z.1, J
    satisfies cutSound_sat_l :=
  ⟪∀ x, Fn0_d(w,w,x) → (∃ N, Fn0_d(w,pool,N) ∧
      (∀ n ∈ w, ∃ E, Td_section_test_d(w,κ,Q₀,T₀,x,N,n,E)) ∧ Coherent(κ,N) ∧ Threaded(w,κ,N)) →
      tp_projection_sat_l(w,w,Q,H,T,x)⟫

set_predicate PoolLaw / poolLaw_m (w κ pool) in M :=
  ⟪∀ U, U ∈ pool ↔ ∃ n D, n ∈ w ∧ Rq_words_d(n,κ,D) ∧
    FilterZF.maximal_sat_d(D,U) ∧ Ed_complete_d(κ,D,U)⟫
end Syntax

private theorem cutSound_image {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {w Q H T κ Q₀ T₀ pool : M.Domain}
    (h : CutSound Z w Q H T κ Q₀ T₀ pool) : CutSound W (j w) (j Q) (j H) (j T) (j κ) (j Q₀) (j T₀) (j pool) := by
  let r : Env M 8 := ⟨fun n => [w,Q,H,T,κ,Q₀,T₀,pool].get n,fun _ => w⟩
  exact (cutSound_sat_l W (image_env_l j r) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7)).mp ((el _ (cutSound_m_freeClosed _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl) r).mp ((cutSound_sat_l Z r (.bound 0) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr h))

private theorem poolLaw_image {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {w κ pool : M.Domain}
    (h : CompletePool (M := M) w κ pool) : CompletePool (M := N) (j w) (j κ) (j pool) := by
  let r : Env M 3 := ⟨fun n => [w,κ,pool].get n,fun _ => w⟩
  exact (poolLaw_sat_l W.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (poolLaw_m_freeClosed _ _ _ rfl rfl rfl) r).mp
      ((poolLaw_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr h))

section Tower
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P G)
    (hw : M.IsOmega w) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C order g)
local_alias "N" => ft_structure_l Z order g
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order g)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

include hw rank car in
/-- A real object σ = j“X in the generic ultrapower, intrinsically
countable there. Important: σ is not the possibly much larger j(X). -/
theorem countable_pointwise_seed (lim : M.IsLimitOrdinal δ) {X : M.Domain} (hX : M.mem X V) :
    ∃ σ : N.Domain, N.CardinalLessOrEqual IN σ (a.j w) ∧
      ∀ q, N.mem q σ ↔ ∃ x, M.mem x X ∧ a.j x = q := by
  obtain ⟨s,u,_,iu,small,exactSeed,_⟩ := ct_generic_seed_l C hw lim rank car order g hX
  have pts (p : M.Domain) (hp : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  have eq := (ft_image_eq_l Z order g pts iu (a.image w)).mpr rfl
  refine ⟨ft_class_l Z order g s,eq ▸ small,fun q => (exactSeed q).trans ?_⟩
  exact exists_congr fun x => and_congr_right fun _ =>
    ⟨fun h => (ft_image_eq_l Z order g pts (a.image x) h).mpr rfl,fun e => e ▸ a.image x⟩
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z g
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

include hw rank car

private theorem exact_old_omega (lim : M.IsLimitOrdinal δ) (wδ : M.mem w δ) :
    N.IsOmega (j w) ∧ ∀ q, N.mem q (j w) ↔ ∃ n, M.mem n w ∧ j n = q := by
  obtain ⟨u,iu,omega,eq⟩ := ct_generic_omega_l C hw lim rank car order g (ZF.v_ordinal_mem_l I Z rank wδ)
  have pts (p : M.Domain) (hp : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  have id := (ft_image_eq_l Z order g pts iu (a.image w)).mpr rfl
  subst u
  exact ⟨omega,fun q => (eq q).trans (exists_congr fun n => and_congr_right fun _ =>
    ⟨fun h => (ft_image_eq_l Z order g pts (a.image n) h).mpr rfl,fun eq => eq ▸ a.image n⟩)⟩

private theorem prefix_named {X m s : M.Domain} {f : D.Domain} {t : N.Domain}
    (el : Elementary j) (indices : ∀ q, N.mem q (j w) ↔ ∃ n, M.mem n w ∧ j n = q)
    (hm : M.mem m w) (fs : Fn0_d m X s) (sub : D.MemberSubset (e s) f)
    (rows : ∀ n y, M.mem n w → M.mem y X → Rd_entry_d (e n) (e y) f → Rd_entry_d (j n) (j y) t) :
    N.MemberSubset (j s) t := by
  have jf := Measure.lift_fn Z ZN j el fs
  have pts (p : M.Domain) (hp : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  have mem {b c : M.Domain} := ft_image_member_l Z order g pts (a.image b) (a.image c)
  have ow : N.IsOrdinal (j w) := by
    let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
    exact ((Formula.satisfies_isOmega_iff (image_env_l j ρ) .newest).mp
      ((el _ (by simp -implicitDefEqProofs) ρ).mp ((Formula.satisfies_isOmega_iff ρ .newest).mpr hw))).isOrdinal (ZF.modelsKP ZN)
  intro p hp
  obtain ⟨l,lm,v,_,pr⟩ := jf.1 p hp
  obtain ⟨n,nw,ne⟩ := (indices l).mp (ow.transitive (j m) (mem.mpr hm) l lm)
  subst l
  obtain ⟨y,yX,edge⟩ := fs.2.1 n (mem.mp lm)
  have ej := Measure.lift_edge Z ZN j el edge
  have eq := (fn0_function_l (ZF.modelsKP ZN) jf).1.2 (j n) (j y) v ej ⟨p,pr,hp⟩
  subst v
  obtain ⟨q,qpr,qs⟩ := (image_entry_iff_l e a.e.inj a.e.full (KP.exists_pair (ZF.modelsKP Z)) ZD.1 n y s).mp edge
  obtain ⟨r,rpr,rt⟩ := rows n y nw yX ⟨q,qpr,sub q qs⟩
  exact kpair_unique_l N ZN.1 rpr pr ▸ rt

/-- Every internally finite prefix of a named new function is a genuine
pointwise image of an old finite word. No standardness of ω is needed. -/
private theorem lifted_prefix {X m : M.Domain} {f : D.Domain} {t b : N.Domain}
    (hω : D.IsOmega (e w)) (el : Elementary j)
    (indices : ∀ q, N.mem q (j w) ↔ ∃ n, M.mem n w ∧ j n = q)
    (hm : M.mem m w) (ff : Fn0_d (e w) (e X) f) (ft : Fn0_d (j w) (j X) t)
    (rows : ∀ n y, M.mem n w → M.mem y X → Rd_entry_d (e n) (e y) f → Rd_entry_d (j n) (j y) t)
    (fb : Fn0_d (j m) (j X) b) (bt : N.MemberSubset b t) :
    ∃ s, j s = b := by
  obtain ⟨c,cut⟩ := ZF.exists_restriction ZD (kp_pair_l (ZF.modelsKP ZD)) f (e m)
  have em := a.e.mem.mpr hm
  have funf := fn0_function_l (ZF.modelsKP ZD) ff
  have fc := cut.isSetFunctionFromTo funf (hω.transitive (ZF.modelsKP ZD) _ em)
  obtain ⟨n,s,_,fs,en,sc⟩ := image_finite_function_pull_l Z ZD e a.e.inj a.e.full hw hω em fc
  have eq := a.e.inj en
  subst n c
  have sub := prefix_named C order g hw rank car a el indices hm (fn0_of_function_l (ZF.modelsKP Z) fs)
    ((ds_restrict_iff_l _ fc funf.1).mp cut) rows
  have fs' := fn0_function_l (ZF.modelsKP ZN) (Measure.lift_fn Z ZN j el (fn0_of_function_l (ZF.modelsKP Z) fs))
  have ft' := fn0_function_l (ZF.modelsKP ZN) ft
  exact ⟨s,((ds_restrict_iff_l IN fs' ft'.1).mpr sub).eq ZN.1
    ((ds_restrict_iff_l IN (fn0_function_l (ZF.modelsKP ZN) fb) ft'.1).mpr bt)⟩

/-- Every genuinely new bounded branch through the *check* of the
old high tree in V[G] yields a measured branch of the moved low tree
in N, with every measure in the exact countable seed σ=j“pool.
Neither column of the input branch is assumed to be an old real. -/
theorem tower_measured_of_checked_branch (wd : Woodin_d I δ)
    {L Q T κ Q₀ T₀ pool F : M.Domain} {σ : N.Domain}
    (seed : ∀ q, N.mem q σ ↔ ∃ U, M.mem U pool ∧ j U = q)
    (fixed : FixedHeight (M := M) w L Q T κ Q₀ T₀ pool F)
    {x f : D.Domain} (path : Through (M := D) (e w) (e L) (e Q) (e T) x f) :
    ∃ y : N.Domain, i y = x ∧ Fn0_d (j w) (j w) y ∧
      Td_measured_projection_d (j w) (j κ) (j Q₀) (j T₀) σ y := by
  have wood := wd
  obtain ⟨w',_,hw',wδ,reg,_,_,_⟩ := wood
  have ww := hw'.eq_l Z.1 hw
  subst w'
  have el : Elementary j := countable_elementary C order g hw rank car a
  obtain ⟨_,indices⟩ := exact_old_omega C order g hw rank car a reg.isLimitOrdinal wδ
  have ew := image_omega_kp_l e a.e.inj a.e.full Z (ZF.modelsKP ZD) hw
  obtain ⟨fx,ff,through⟩ := path
  have lift {X : M.Domain} {f' : D.Domain} (hf : Fn0_d (e w) (e X) f') :
      ∃ t : N.Domain, Fn0_d (j w) (j X) t ∧ ∀ n y, M.mem n w → M.mem y X →
        (Rd_entry_d (j n) (j y) t ↔ Rd_entry_d (e n) (e y) f') := by
    obtain ⟨t,lift⟩ := ct_named_function_l C hw wd rank car order g e a.e.inj a.e.full a.ground hf
    obtain ⟨fn,rows⟩ := lift _ _ (a.image w) (a.image X)
    exact ⟨t,fn,fun n y h h' => rows n y _ _ h h' (a.image n) (a.image y)⟩
  obtain ⟨y,fy,yRows⟩ := lift fx
  obtain ⟨t,ft,tRows⟩ := lift ff
  have mem {b c : M.Domain} : N.mem (j b) (j c) ↔ M.mem b c := by
    have pts (p : M.Domain) (hp : G p) : ∃ x, M.mem x p := by
      obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p hp).1).1
      exact stat.2.2.1
    exact ft_image_member_l Z order g pts (a.image b) (a.image c)
  have lifted : Through (M := N) (j w) (j L) (j Q) (j T) y t := by
    refine ⟨fy,ft,fun n nw => ?_⟩
    obtain ⟨m,mw,rfl⟩ := (indices n).mp nw
    obtain ⟨s,b,c,fs,sx,fb,bf,cT,fc,zip⟩ := through (e m) (a.e.mem.mpr mw)
    obtain ⟨s',fs',se⟩ : ∃ d, Fn0_d m w d ∧ e d = s := by
      obtain ⟨l,d,_,fd,eq,ds⟩ := image_finite_function_pull_l Z ZD e a.e.inj a.e.full hw ew
        (a.e.mem.mpr mw) (fn0_function_l (ZF.modelsKP ZD) fs)
      exact ⟨d,a.e.inj eq ▸ fn0_of_function_l (ZF.modelsKP Z) fd,ds⟩
    obtain ⟨b',fb',be⟩ : ∃ d, Fn0_d m L d ∧ e d = b := by
      obtain ⟨l,d,_,fd,eq,ds⟩ := image_finite_function_pull_l Z ZD e a.e.inj a.e.full hw ew
        (a.e.mem.mpr mw) (fn0_function_l (ZF.modelsKP ZD) fb)
      exact ⟨d,a.e.inj eq ▸ fn0_of_function_l (ZF.modelsKP Z) fd,ds⟩
    obtain ⟨c',c'T,ce⟩ := (a.e.full T c).mp cT
    subst s b c
    have fc' := (fe_fn_image_l Z.1 ZD.1 e a.e.inj a.e.full m Q c').mpr fc
    have z := (rq_zip_image_l Z ZD e a.e.inj a.e.full
      (fn0_function_l (ZF.modelsKP Z) fs').1.1 (fn0_function_l (ZF.modelsKP Z) fb').1.1
      (fn0_function_l (ZF.modelsKP Z) fc').1.1).mpr zip
    exact ⟨j s',j b',j c',Measure.lift_fn Z ZN j el fs',
      prefix_named C order g hw rank car a el indices mw fs' sx (fun n v hn hv => (yRows n v hn hv).mpr),
      Measure.lift_fn Z ZN j el fb',
      prefix_named C order g hw rank car a el indices mw fb' bf (fun n v hn hv => (tRows n v hn hv).mpr),
      mem.mpr c'T,Measure.lift_fn Z ZN j el fc',zip_image Z ZN el z⟩
  have moved := fixedHeight_image Z ZN el fixed
  obtain ⟨B,good,selection⟩ := moved.2.2 y t lifted
  have measured : Td_measured_projection_d (j w) (j κ) (j Q₀) (j T₀) σ y := by
    refine ⟨B,good.1.retarget_l (fun {n U} nU => ?_),good.2⟩
    obtain ⟨m,mw,eq⟩ := (indices n).mp (good.1.bound_l nU).1
    subst n
    obtain ⟨b,fb,bt,bU⟩ := selection (j m) U nU
    obtain ⟨s,rfl⟩ := lifted_prefix C order g hw rank car a ew el indices mw ff ft
      (fun k v h h' => (tRows k v h h').mpr) fb bt
    obtain ⟨W,sW⟩ := (hasValue_image Z ZN el (x := s) (F := F)).mpr ⟨U,bU⟩
    have eq := moved.2.1 (j s) (j W) U (Measure.lift_edge Z ZN j el sW) bU
    exact (seed U).mpr ⟨W,fixed.1 s W sW,eq⟩
  obtain ⟨we,ne⟩ := Measure.copy_omega C order g hw wd rank car a
  have yi := (fe_fn_image_l ZN.1 ZD.1 i a.i.inj a.i.full _ _ _).mp fy
  rw [we] at yi
  refine ⟨y,?_,fy,measured⟩
  apply (fn0_function_l (ZF.modelsKP ZD) yi).1.1.eq_of_pairMember_iff ZD.1
    (fn0_function_l (ZF.modelsKP ZD) fx).1.1
  intro n v
  constructor
  · intro row
    obtain ⟨n₀,hn,rfl⟩ := (a.e.full w n).mp (yi.bound_l row).1
    obtain ⟨v₀,hv,rfl⟩ := (a.e.full w v).mp (yi.bound_l row).2
    apply (yRows n₀ v₀ hn hv).mp
    exact (image_entry_iff_l i a.i.inj a.i.full (KP.exists_pair (ZF.modelsKP ZN)) ZD.1 _ _ _).mpr
      ((ne ⟨n₀,hn⟩).symm ▸ (ne ⟨v₀,hv⟩).symm ▸ row)
  · intro row
    obtain ⟨n₀,hn,rfl⟩ := (a.e.full w n).mp (fx.bound_l row).1
    obtain ⟨v₀,hv,rfl⟩ := (a.e.full w v).mp (fx.bound_l row).2
    exact (ne ⟨n₀,hn⟩) ▸ (ne ⟨v₀,hv⟩) ▸
      (image_entry_iff_l i a.i.inj a.i.full (KP.exists_pair (ZF.modelsKP ZN)) ZD.1 _ _ _).mp
        ((yRows n₀ v₀ hn hv).mpr row)
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)

/-- Steel's two-universe sandwich for every old tree on ω×δ.
Every real projected by the check tree (in the extension) has a
countable-pool measure witness upstairs (in N); every such witness
projects through the full elementary image. The right inclusion need
not be an equality for a lone non-absolutely-complemented tree. -/
theorem woodin_stationary_pool_sandwich (wd : Woodin_d I δ)
    {η Q H T : M.Domain} (ηδ : M.mem η δ) (q : M.IsCartesianProduct I Q w δ)
    (hs : Fseq_space_d I w Q H) :
    ∃ κ pool Q₀ F₀ T₀, ∃ σ : N.Domain, M.mem η κ ∧ M.mem κ δ ∧
      M.IsCartesianProduct I Q₀ w κ ∧ Fseq_space_d I w Q₀ F₀ ∧
      (∀ b, M.mem b T₀ ↔ M.mem b F₀ ∧ M.mem b T) ∧
      CompletePool (M := M) w κ pool ∧ N.CardinalLessOrEqual IN σ (j w) ∧
      (∀ U, N.mem U σ ↔ ∃ t, M.mem t pool ∧ j t = U) ∧
      (∀ U, N.mem U σ → ∃ n X, N.mem n (j w) ∧ Rq_words_d n (j κ) X ∧
        FilterZF.Maximal_d (ℳ := N) X U ∧ Ed_complete_d (j κ) X U) ∧
      (∀ x, Tp_projection_d ID (e w) (e w) (e Q) (e H) (e T) x →
        ∃ y : N.Domain, i y = x ∧ Fn0_d (j w) (j w) y ∧
          Td_measured_projection_d (j w) (j κ) (j Q₀) (j T₀) σ y) ∧
      ∀ y, Fn0_d (j w) (j w) y → Td_measured_projection_d (j w) (j κ) (j Q₀) (j T₀) σ y →
        Tp_projection_d IN (j w) (j w) (j Q) (j H) (j T) y := by
  have wd' := wd
  obtain ⟨w',_,hw',wδ,reg,_,_,_⟩ := wd'
  have ww := hw'.eq_l Z.1 hw
  subst w'
  obtain ⟨κ,pool,large,small,good,each⟩ := woodin_uniform_branch_pool Z wd hw ηδ q (T := T)
  obtainₛ Q₀,low := ⟪w × κ⟫ using I
  obtain ⟨F₀,words⟩ := ZF.fseq_space_exists_l I Z hw Q₀
  obtain ⟨T₀,cut,fam⟩ := each Q₀ F₀ low words
  have vPool := complete_pool_rank Z hw wδ reg.isLimitOrdinal rank small good
  obtain ⟨σ,size,seed⟩ := countable_pointwise_seed C order g hw rank car a reg.isLimitOrdinal vPool
  have el : Elementary j := countable_elementary C order g hw rank car a
  have upool : N.MemberSubset σ (j pool) := by
    intro U hU
    obtain ⟨t,ht,rfl⟩ := (seed U).mp hU
    apply (ft_image_member_l Z order g _ (a.image t) (a.image pool)).mpr ht
    intro p hp
    obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  have truth := poolLaw_image Z ZN el good
  refine ⟨κ,pool,Q₀,F₀,T₀,σ,large,small,low,words,cut,good,size,seed,
    fun U hU => (truth U).mp (upool U hU),fun x hit => ?_,fun y fy h => ?_⟩
  · have ew := image_omega_kp_l e a.e.inj a.e.full Z (ZF.modelsKP ZD) hw
    have ws := image_fseq_l Z ZD e a.e.inj a.e.full hw ew hs
    have prod : D.IsCartesianProduct ID (e Q) (e w) (e δ) := image_product_l e a.e.inj a.e.full q
    have hg := (ct_height_l C hw wd rank car order g e a.e.inj a.e.full a.ground
      i a.i.inj a.i.full a.copy (a.image w) (Measure.copy_omega C order g hw wd rank car a).1).1
    have CD := preserves_zfc_l (ct_order_l Z car order) C g
    let ωe := e w
    let hZF := ZD
    obtainₛ t,id := ⟪idₛ(ωe)⟫ using ID
    have regG := ZFC.hartogs_regular_l ID CD ew ⟨ZF.omega_cardinal_l ID ZD ew,t,id.1⟩ hg
    obtain ⟨L,f,wL,Lδ,path⟩ := bounded_columns_of_projection ZD ew (a.e.mem.mpr wδ) regG prod ws hit
    obtain ⟨L₀,hL,rfl⟩ := (a.e.full δ L).mp Lδ
    obtain ⟨F,allF,unique,branches⟩ := fam L₀ (a.e.mem.mp wL) hL
    exact tower_measured_of_checked_branch C order g hw rank car a wd seed
      (F := F) ⟨allF,unique,branches⟩ path
  · have sound : CutSound Z w Q H T κ Q₀ T₀ pool := by
      intro x fx h
      obtain ⟨b,fb,br,left⟩ := Td_measured_projection_d.branch_l Z C h hw low words fx
      have sub : M.MemberSubset Q₀ Q := by
        intro p hp
        obtain ⟨r,rw,s,sκ,pr⟩ := (low p).mp hp
        exact (q p).mpr ⟨r,rw,s,reg.isCardinal.1.transitive κ small s sκ,pr⟩
      have fh := fb.mono_target_l I sub
      refine ⟨b,fh,(tree_branch_l I Z hw hs fh).mpr (fun n nw => ?_),left⟩
      obtain ⟨t,ht,hb⟩ := (tree_branch_l I Z hw words fb).mp br n nw
      exact ⟨t,((cut t).mp ht).2,hb⟩
    obtain ⟨B,Bf,valid⟩ := h
    exact cutSound_image Z ZN el sound y fy ⟨B,Bf.mono_target_l upool,valid⟩

end Tower
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
