import UltimateL_WoodinGHRowHC
import UltimateL_WoodinGHHCSyntaxByNames

/-! The literal anchor row is itself a real formula, with no auxiliary
ordinal or named transitive carrier. The four code witnesses are bound
reals; they are pinned to the literal parameters by GhRealHCRoot. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
open UltimateL.Sealing
variable {M V : Structure.{0}} (Z : M.Models ZF) (C : V.Models ZFC)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def ghBindOmegaHC (ψ : Kh_form_m 5) : Kh_form_m 4 :=
  .existsE (.conj (Kh_form_m.of_formula_l (fn0_m .newest .newest (.bound 3))
    (fn0_m_freeClosed _ _ _ rfl rfl rfl))
    (kh_rename_m ψ (fun i => [1,2,0,3,4].get i)))

private theorem gh_row_hc_mem {ω : M.Domain} (x) (hx : Kh_counted_d ω x) (y) (hy : M.mem y x) :
    Kh_counted_d ω y := by
  obtain ⟨T,h,tr,xt,rest⟩ := hx
  exact ⟨T,h,tr,tr x xt y hy,rest⟩

include Z in
private theorem gh_bind_omega_truth {ω R f g E a x : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (ar : M.mem a R) (xr : M.mem x R)
    (ψ : Kh_form_m 5) :
    Kh_truth_d E (Kh_counted_d ω) (ghBindOmegaHC ψ) (fun j => [a,x,f,g].get j) ↔
      Kh_truth_d E (Kh_counted_d ω) ψ (fun j => [a,x,ω,f,g].get j) := by
  let v : Fin 4 → M.Domain := fun j => [a,x,f,g].get j
  obtain ⟨wh,sm⟩ := gh_counted_omega_reals Z real.1
  have test u (uh : Kh_counted_d ω u) :
      Kh_truth_d E (Kh_counted_d ω) (Kh_form_m.of_formula_l (fn0_m .newest .newest (.bound 3))
        (fn0_m_freeClosed _ _ _ rfl rfl rfl)) (Fin.cases u v) ↔ Fn0_d u u f := by
    have args : ∀ j, Kh_counted_d ω (Fin.cases u v j) :=
      Fin.cases uh (Fin.cases (sm a (fn0_of_function_l (ZF.modelsKP Z) ((real.2 _).mp ar)))
        (Fin.cases (sm x (fn0_of_function_l (ZF.modelsKP Z) ((real.2 _).mp xr)))
        (Fin.cases (sm f idx.fst) (Fin.cases (sm g idx.snd) (fun j => j.elim0)))))
    exact (kh_delta0_truth_l Z.1 E gh_row_hc_mem _ _ (fn0_delta_l ..) _ args wh).trans
      (fn0_sat_l Z.1 ⟨Fin.cases u v,fun _ => ω⟩ .newest .newest (.bound 3))
  have known u (uf : Fn0_d u u f) : u = ω := by
    apply Z.1.eq_of_same_members
    intro i
    constructor
    · intro h
      obtain ⟨j,_,ij⟩ := uf.2.1 i h
      exact (idx.fst.bound_l ij).1
    · intro h
      obtain ⟨j,_,ij⟩ := idx.fst.2.1 i h
      exact (uf.bound_l ij).1
  have eq : (Fin.cases ω v : Fin 5 → M.Domain) ∘ (fun j : Fin 5 => [1,2,0,3,4].get j) =
      fun j => [a,x,ω,f,g].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))
  have body := kh_rename_truth_l (M := M) (A := E) (P := Kh_counted_d ω) ψ
    (fun j : Fin 5 => [1,2,0,3,4].get j) (Fin.cases ω v)
  rw [eq] at body
  have exactRow := body
  change Kh_truth_d E (Kh_counted_d ω) (ghBindOmegaHC ψ) v ↔ _
  simp only [ghBindOmegaHC,Kh_truth_d]
  constructor
  · rintro ⟨u,uh,h,t⟩
    have eq := known u ((test u uh).mp h)
    subst u
    exact exactRow.mp t
  · intro h
    exact ⟨ω,wh,(test ω wh).mpr idx.fst,exactRow.mpr h⟩

private noncomputable def pinCode_t (i j : Fin 8) : Rt_form_m 8 :=
  .conj (kc_rt_rename_m kc_valid_t (fun k => [6,7,i].get k))
    (kc_rt_rename_m gh_real_hc_root_t (fun k => [6,7,i,j].get k))

/-- Free slots are the literal reals a,x,f,g. -/
noncomputable def ghFourReal (ψ : Kh_form_m 5) : Rt_form_m 4 :=
  .existsR (.existsR (.existsR (.existsR (.conj (pinCode_t 3 4) (.conj (pinCode_t 2 5)
    (.conj (pinCode_t 1 6) (.conj (pinCode_t 0 7)
      (kc_hc_compile_m (ghBindOmegaHC ψ) 6 7 (fun j => [3,2,1,0].get j)))))))))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
include Z in
theorem gh_four_real_by_recovery {ω R f g E a x : M.Domain} (real : Baire_d J ω R)
    (recover : ∀ {z f g b}, (∀ a, ¬ M.mem a z) → M.mem z ω →
      Kc_index_d J ω f g → M.mem b R → Rt_truth_d E R kc_valid_t (fun i => [f,g,b].get i) →
      ∃ y, Kh_counted_d ω y ∧ Kh_name_d ω z f g b y)
    (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R) (ar : M.mem a R) (xr : M.mem x R)
    (ψ : Kh_form_m 5) :
    Rt_truth_d E R (ghFourReal ψ) (fun j => [a,x,f,g].get j) ↔ Kh_truth_d E (Kh_counted_d ω) ψ (fun j => [a,x,ω,f,g].get j) := by
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  let v : Fin 4 → M.Domain := fun j => [a,x,f,g].get j
  let t : Fin 4 → Fin 8 := fun j => [3,2,1,0].get j
  let vs (ba bx bf bg : M.Domain) : Fin 8 → M.Domain :=
    Fin.cases bg (Fin.cases bf (Fin.cases bx (Fin.cases ba v)))
  have re k : M.mem k R ↔ Fn0_d ω ω k :=
    (real.2 k).trans ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩
  have truth (ba bx bf bg : M.Domain)
      (pass : ∀ k, Kh_name_d ω z f g (vs ba bx bf bg (t k)) (v k)) :
      Rt_truth_d E R (kc_hc_compile_m (ghBindOmegaHC ψ) 6 7 t) (vs ba bx bf bg) ↔
        Kh_truth_d E (Kh_counted_d ω) ψ (fun j => [a,x,ω,f,g].get j) :=
    (gh_hc_compile_by_actual_names Z real.1 hz zw re
      (fun i br v => recover hz zw i br v) sub
      (ghBindOmegaHC ψ) 6 7 t (vs ba bx bf bg) v idx pass).trans (gh_bind_omega_truth Z real idx ar xr ψ)
  have pin (u : Fin 8 → M.Domain) (i j : Fin 8) (uf : u 6 = f) (ug : u 7 = g)
      (br : M.mem (u i) R) (yr : M.mem (u j) R) :
      Rt_truth_d E R (pinCode_t i j) u ↔ Kh_name_d ω z f g (u i) (u j) := by
    have e₃ : u ∘ (fun k : Fin 3 => [6,7,i].get k) = fun k => [f,g,u i].get k :=
      funext (Fin.cases uf (Fin.cases ug (Fin.cases rfl (fun k => k.elim0))))
    have e₄ : u ∘ (fun k : Fin 4 => [6,7,i,j].get k) = fun k => [f,g,u i,u j].get k :=
      funext (Fin.cases uf (Fin.cases ug (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
    have r₃ := kc_rt_rename_truth_l kc_valid_t (fun k => [6,7,i].get k) E R u
    have r₄ := kc_rt_rename_truth_l gh_real_hc_root_t (fun k => [6,7,i,j].get k) E R u
    rw [e₃] at r₃
    rw [e₄] at r₄
    refine (and_congr r₃ r₄).trans ⟨?_,?_⟩
    · rintro ⟨va,pn⟩
      obtain ⟨y,_,ny⟩ := recover hz zw idx br va
      exact ((gh_real_hc_root_truth Z real idx hz zw yr ny).mp pn) ▸ ny
    · intro name
      have pn := (gh_real_hc_root_truth (E := E) Z real idx hz zw yr name).mpr rfl
      obtain ⟨D,T,F,iso⟩ := name
      exact ⟨iso.valid_l Z real.1 hz zw re idx ((re _).mp br),pn⟩
  have enc (y : M.Domain) (yr : M.mem y R) :
      ∃ b, M.mem b R ∧ Kh_name_d ω z f g b y := by
    obtain ⟨T,h,cover⟩ := (gh_counted_omega_reals Z real.1).2 y ((re _).mp yr)
    obtain ⟨b,D,F,br,iso⟩ := kc_object_encode_l Z real.1 zw idx cover
    exact ⟨b,(re _).mpr br.1,D,T,F,iso⟩
  have fr := (re _).mpr idx.fst
  have gr := (re _).mpr idx.snd
  change Rt_truth_d E R (ghFourReal ψ) v ↔ _
  simp only [ghFourReal,Rt_truth_d]
  constructor
  · rintro ⟨ba,bar,bx,bxr,bf,bfr,bg,bgr,pa,px,pf,pg,h⟩
    let u := vs ba bx bf bg
    have names : ∀ k, Kh_name_d ω z f g (u (t k)) (v k) :=
      Fin.cases ((pin u 3 4 rfl rfl bar ar).mp pa)
        (Fin.cases ((pin u 2 5 rfl rfl bxr xr).mp px)
          (Fin.cases ((pin u 1 6 rfl rfl bfr fr).mp pf)
            (Fin.cases ((pin u 0 7 rfl rfl bgr gr).mp pg) (fun k => k.elim0))))
    exact (truth ba bx bf bg names).mp h
  · intro h
    obtain ⟨ba,bar,na⟩ := enc a ar
    obtain ⟨bx,bxr,nx⟩ := enc x xr
    obtain ⟨bf,bfr,nf⟩ := enc f fr
    obtain ⟨bg,bgr,ng⟩ := enc g gr
    let u := vs ba bx bf bg
    have names : ∀ k, Kh_name_d ω z f g (u (t k)) (v k) :=
      Fin.cases na (Fin.cases nx (Fin.cases nf (Fin.cases ng (fun k => k.elim0))))
    exact ⟨ba,bar,bx,bxr,bf,bfr,bg,bgr,(pin u 3 4 rfl rfl bar ar).mpr na,
      (pin u 2 5 rfl rfl bxr xr).mpr nx,(pin u 1 6 rfl rfl bfr fr).mpr nf,
      (pin u 0 7 rfl rfl bgr gr).mpr ng,(truth ba bx bf bg names).mpr h⟩

include Z C in
theorem gh_four_real_truth (e : FullMap M V) {ω R f g E a x : M.Domain} (real : Baire_d J ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R)) (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R) (ar : M.mem a R) (xr : M.mem x R)
    (ψ : Kh_form_m 5) :
    Rt_truth_d E R (ghFourReal ψ) (fun j => [a,x,f,g].get j) ↔ Kh_truth_d E (Kh_counted_d ω) ψ (fun j => [a,x,ω,f,g].get j) :=
  gh_four_real_by_recovery Z real
    (fun {_ _ _ _} hz zw i br v => gh_valid_name_full_reals Z C e real full i hz zw br v) idx sub ar xr ψ

/-- Internal DC suffices to recover every valid HC name. No outer ZFC model is required. -/
theorem gh_four_real_truth_dc {ω R f g E a x : M.Domain} (real : Baire_d J ω R)
    (dc : Dc_d J ω) (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R) (ar : M.mem a R) (xr : M.mem x R)
    (ψ : Kh_form_m 5) :
    Rt_truth_d E R (ghFourReal ψ) (fun j => [a,x,f,g].get j) ↔ Kh_truth_d E (Kh_counted_d ω) ψ (fun j => [a,x,ω,f,g].get j) :=
  gh_four_real_by_recovery Z real
    (fun {_ _ _ _} hz zw i br v => kc_valid_name_l Z real.1 dc hz zw
      (fun b => (real.2 b).trans ⟨fn0_of_function_l (ZF.modelsKP Z),
        fn0_function_l (ZF.modelsKP Z)⟩) i br v) idx sub ar xr ψ

noncomputable def gh_row_real_t : Rt_form_m 4 := ghFourReal gh_row_hc_t

include Z C in
theorem gh_row_real_truth (e : FullMap M V) {ω R f g E P a x : M.Domain} (real : Baire_d J ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R)) (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R) (ar : M.mem a R) (xr : M.mem x R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
     ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) :
    Rt_truth_d E R gh_row_real_t (fun j => [a,x,f,g].get j) ↔ GhRealRow Z ω R P a x :=
  (gh_four_real_truth Z C e real full idx sub ar xr gh_row_hc_t).trans
    (gh_row_hc_truth Z real idx ar xr read)

#print axioms gh_four_real_by_recovery
#print axioms gh_four_real_truth
#print axioms gh_four_real_truth_dc
#print axioms gh_row_real_truth
end UltimateL.Intro.RankMarker
