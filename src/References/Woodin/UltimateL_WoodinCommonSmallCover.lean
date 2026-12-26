import UltimateL_WoodinSeedCutForcing
import UltimateL_TreeComplement
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite

/-! # Upward comparison of the same Woodin tree pair under common small forcing

A full inclusion with set-sized range that contains all outer subsets of μ
carries the forced cover for a μ-small poset to the genuinely same poset on
the outer side. The lifting uses bounded names for the actual outer real,
not only the old reals of the ground model. No forcing-genericity hypothesis
on a different (e.g. elementary-image) poset is made or concluded.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (C : M.Models ZFC) (W : N.Models ZF) (e : FullMap M N)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include W in
/-- Push the actual forcing assertion for the original pair, pointwise
over arbitrary generics of the image poset. -/
theorem force_cover_up_small {μ w P U H Y F T S : M.Domain} {V : N.Domain}
    (count : ∃ s : Nat → N.Domain, Function.Surjective s)
    (range : ∀ y, N.mem y V ↔ ∃ a, e.map a = y)
    (closed : SubsetCover e μ) (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ)
    (small : M.CardinalLessOrEqual I P μ) (ord : Cond_order_d M P U P)
    (letters : M.IsCartesianProduct I Y w H)
    (cov : Cr_force_cover_d (M := M) P U w Y F T S) :
    Cr_force_cover_d (M := N) (e.map P) (e.map U) (e.map w)
      (e.map Y) (e.map F) (e.map T) (e.map S) := by
  obtain ⟨s,onto⟩ := count
  have ext := Z.1
  obtainₛ D,prod := ⟪w × w⟫ using I
  have smD := ZF.infinite_product_l I Z hw inf inf.2 inf.2 prod
  let ON := image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full ord
  intro b' hb' ne
  let a : Fin 5 → N.Domain := fun i => [e.map w,e.map Y,e.map F,e.map T,e.map S].get i
  obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l N W hb' (a i)).imp fun _ h => h.1)
  have names i := check_name_l N (check_range_l N W) hb' (check i)
  refine ⟨τ,check,forces_countable_l ON W s onto cr_tree_total_m cr_tree_total_m_freeClosed
    ⟨τ,fun _ => b'⟩ names hb' ne ?_⟩
  intro G g gb ρ values
  let E := extension_l N W (e.map P) (e.map U) (e.map P) G
  let ZE := preserves_zf_l ON W g
  let g₀ := g.ground_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full
  let L := extension_l M Z P U P (G ∘ e.map)
  let ZL := preserves_zf_l ord Z g₀
  obtain ⟨k,kc,kf,ki⟩ := check_map_l ON W g gb
  have kg q := (gval_check_map_l ON W g gb k kc q (k q)).mpr rfl
  obtain ⟨b,_,rfl⟩ := (e.full P b').mp hb'
  obtain ⟨j,jc,jf,ji⟩ := check_map_l ord Z g₀ gb
  have jg q := (gval_check_map_l ord Z g₀ gb j jc q (j q)).mpr rfl
  obtain ⟨i,comm,read⟩ := common_lift_of_set_range Z W e ord g range j jg k kg
  have total := cov.truth_l C ord g₀ j jg
  have same (i : Fin 5) : ρ.bound i = k (a i) := qval_unique_l (values i) (kc _ _ (check i))
  have eq : ρ.bound = fun i => [k (e.map w),k (e.map Y),k (e.map F),k (e.map T),k (e.map S)].get i :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun l => l.elim0))))))
  apply (cr_tree_total_sat_l ZE ρ).mpr
  rw [eq]
  intro x real
  change Fn0_d (k (e.map w)) (k (e.map w)) x at real
  have prodN := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full prod
  have prodE := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k ki kf prodN
  have sub : E.MemberSubset x (k (e.map D)) := fun z hz => (prodE z).mpr (real.1 z hz)
  obtain ⟨t,bounded,vx⟩ := common_small_subset_name Z W e ord g closed hw inf small smD k kg gb sub
  obtain ⟨y,vy⟩ := name_value_l (R:=U) (z:=P) (U:=G ∘ e.map) (bounded.name_l Z (g₀.proper b gb).1)
  have xy : i.map y = x := qval_unique_l (read t y vy) vx
  have fy : Fn0_d (j w) (j w) y := (image_fn0_weak_iff_l (ZF.modelsKP ZL) ZE.1 i.map i.inj i.full).mpr
    (by simpa only [comm,xy] using real)
  have jl := image_product_l (hEN:=ZL.1) (hPN:=KP.exists_pair (ZF.modelsKP ZL)) j ji jf letters
  have push {A : M.Domain} (pa : Tp_projection_d (kp_pair_l (ZF.modelsKP ZL)) (j w) (j w) (j Y) (j F) (j A) y) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (k (e.map w)) (k (e.map w))
        (k (e.map Y)) (k (e.map F)) (k (e.map A)) x := by
    simpa only [comm,xy] using (Tp_projection_d.image_l ZL ZE i.map i.inj i.full jl pa)
  exact (total y fy).imp (push (A:=T)) (push (A:=S))

#print axioms force_cover_up_small

/-- For an exact lower-model pair, all old sections are identified in the
outer ground and its **two-sided** complement assertion is forced for the
same small poset, using the same witnesses and the same real coding. -/
theorem force_complement_up_small (D : N.Models ZFC)
    {μ w R A H Y F T S P U : M.Domain} {V : N.Domain}
    (count : ∃ s : Nat → N.Domain, Function.Surjective s)
    (range : ∀ y, N.mem y V ↔ ∃ a, e.map a = y)
    (closed : SubsetCover e μ) (inf : M.IsInfiniteCardinal I w μ)
    (small : M.CardinalLessOrEqual I P μ) (ord : Cond_order_d M P U P)
    (pair : GroundPair Z w R A H Y F T S)
    (cov : Cr_force_cover_d (M := M) P U w Y F T S) :
    GroundPair (ZFC.models_zf_l D) (e.map w) (e.map R) (e.map A) (e.map H)
      (e.map Y) (e.map F) (e.map T) (e.map S) ∧
    ForcesChecked (e.map P) (e.map U) complement_m
      (fun i => [e.map w,e.map Y,e.map F,e.map T,e.map S].get i) := by
  let W := ZFC.models_zf_l D
  obtain ⟨baire,alph,words,pos,neg,ground⟩ := pair
  have ext := Z.1
  obtainₛ B,prod := ⟪w × w⟫ using I
  have all := subsetCover_small Z W e closed (ZF.infinite_product_l I Z baire.1 inf inf.2 inf.2 prod)
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) baire.1
  have prodN := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full prod
  have baire' : Baire_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map R) := by
    refine ⟨om,fun x => ⟨fun hx => ?_,fun fx => ?_⟩⟩
    · obtain ⟨t,ht,rfl⟩ := (e.full R x).mp hx
      exact image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full ((baire.2 t).mp ht)
    · have fn := fn0_of_function_l (ZF.modelsKP W) fx
      obtain ⟨t,rfl⟩ := all x (fun u hu => (prodN u).mpr (fn.1 u hu))
      exact e.mem.mpr ((baire.2 t).mpr (fn0_function_l (ZF.modelsKP Z)
        ((image_fn0_weak_iff_l (ZF.modelsKP Z) W.1 e.map e.inj e.full).mpr fn)))
  have target : GroundPair W (e.map w) (e.map R) (e.map A) (e.map H)
      (e.map Y) (e.map F) (e.map T) (e.map S) :=
    ⟨baire', image_product_l e.map e.inj e.full alph,
      image_fseq_l Z W e.map e.inj e.full baire.1 om words,
      image_tree_l e.map e.inj e.full pos, image_tree_l e.map e.inj e.full neg,
      old_projections C W e.map e.inj e.full baire baire' alph words pos neg ground⟩
  exact ⟨target,force_complement D (image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full ord)
    target (force_cover_up_small C W e count range closed baire.1 inf small ord alph cov)⟩

#print axioms force_complement_up_small

end UltimateL.Intro.WeakCollapse
