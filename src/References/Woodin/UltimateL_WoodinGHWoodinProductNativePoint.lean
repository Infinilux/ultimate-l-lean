import UltimateL_WoodinGHWoodinProductGlobal
import UltimateL_WoodinGHWoodinProductGeneric
import UltimateL_WoodinGHLarsonFibreAtomic

/-! # The product real-point generic is a literal set of the same universe

An internal tag relation T (the set of local code-membership answers) defines
a class of native values. Its separation on the image Boolean algebra is an
actual ambient set, not a metatheoretic predicate. Consequently the standard
forcing extension by those names has a full transitive realization over the
*same* universe, containing this very filter and fixing all ground objects. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc
local_alias "W" => ZFC.models_zf_l (model_zfc Z params u)

set_predicate Tagged / tagged_m (U T f) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ b, rd_entry0_sat_l(i,b,f) ∧ rd_entry0_sat_l(i,b,T)⟫

set_predicate NativePoint / nativePoint_m (I U F T y) in M :=
  ⟪∃ f, NativeValue(I,U,F,f,y) ∧ Tagged(U,T,f)⟫

include Z in
theorem tagged {T : M.Domain} (f : Section I F) : Tagged U T f.graph ↔ point u.1 T (germ u.1 f) := by
  constructor
  · rintro ⟨A,au,r⟩
    refine ⟨A,au,fun i hi => ?_⟩
    obtain ⟨b,ib,t⟩ := r i.val hi
    exact (value_eq Z f ib).symm ▸ t
  · rintro ⟨A,au,r⟩
    refine ⟨A,au,fun i ia => ?_⟩
    let j : Index I := ⟨i,u.1.1 A au i ia⟩
    exact ⟨val f j,val_entry f j,r j ia⟩

theorem native_point_iff (T : M.Domain) (q : H.Domain) :
    NativePoint I U F T (e.map q) ↔ point u.1 T q := by
  refine Quotient.inductionOn q (fun f => ?_)
  constructor
  · rintro ⟨g,v,tg⟩
    obtain ⟨X,A,R,z,xt,empty,zx,ss,ga,gv⟩ := v
    let s := stage_formula.mp ss
    let g' := repSection s ga
    have vv : NativeValue I U F g'.graph (e.map (germ u.1 f)) := ⟨X,A,R,z,xt,empty,zx,ss,ga,gv⟩
    have eq := (native_value_equal Z hw dc params u cc (collapse_spec Z hw dc params u cc f) vv).mp rfl
    have same : germ u.1 f = germ u.1 g' := Quotient.sound ((raw_eq Z u.1 f g').mp eq)
    change point u.1 T (germ u.1 f)
    rw [same]
    exact (tagged Z u g').mp tg
  · intro hit
    exact ⟨f.graph,collapse_spec Z hw dc params u cc f,(tagged Z u f).mpr hit⟩

theorem native_filter {B : H.Domain} {T : M.Domain}
    (small : ∀ q, point u.1 T q → H.mem q B) :
    ∃ G : M.Domain, M.MemberSubset G (e.map B) ∧ ∀ q, M.mem (e.map q) G ↔ point u.1 T q := by
  let b := e.map B
  obtainₛ G,gr := ⟪y ∈ b | NativePoint(I,U,F,T,y)⟫
  refine ⟨G,fun y hy => ((gr y).mp hy).1,fun q => (gr _).trans ?_⟩
  rw [native_point_iff Z hw dc params u cc T q]
  exact and_iff_right_of_imp fun h => e.mem.mpr (small q h)

/-- The actual name extension of the full product ground by a product
point, over its literal bounded filter, not an unspecified copy. -/
theorem native_generic_extension {B R z : H.Domain} {T : M.Domain}
    (O : Cond_order_d H B R z) (gen : Generic_d H B R z (point u.1 T)) :
    ∃ G : M.Domain, M.MemberSubset G (e.map B) ∧ (∀ q, M.mem (e.map q) G ↔ point u.1 T q) ∧
      let G₀ := fun p => M.mem (e.map p) G
      let E := extension_l H W B R z G₀
      ∃ (j : FullMap E M) (filter : E.Domain), j.map filter = G ∧
        (∀ a x, Gval_d H B R z G₀ a x → j.map x = e.map a) ∧
        ∀ t x, Qval_d H B R z G₀ t x → GhLarsonFibreValue e B t G (j.map x) := by
  obtain ⟨G,sm,read⟩ := native_filter Z hw dc params u cc (fun q h => (gen.proper q h).1)
  have same : (fun q => M.mem (e.map q) G) = point u.1 T := funext fun q => propext (read q)
  exact ⟨G,sm,read,gh_larson_fibre_extension_grounded Z W e O sm (same.symm ▸ gen)⟩

#print axioms native_filter
#print axioms native_generic_extension
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
