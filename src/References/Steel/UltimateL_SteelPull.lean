import UltimateL_SteelCountable
import UltimateL_GenericRealization

/-!
Forced coverage descends across a full map, including maps whose range
need not be a set in the target. The source is externally well-founded.
The argument uses the negative-condition test of YesMetaZFC's
Cr_force_cover_d.pull_l but realizes the entire smaller generic extension
by evaluation instead of requiring a coded transitive source.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {N : Structure.{u}} {D : Structure.{v}}
    (C : N.Models ZFC) (CD : D.Models ZFC) (i : FullMap N D)
    (wf : WellFounded N.mem) (count : ∃ f : Nat → D.Domain, Function.Surjective f)
local_alias "Z" => ZFC.models_zf_l C
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include wf count CD in
theorem force_cover_down {w P Q H Y F T S : N.Domain}
    (hw : N.IsOmega w) (ord : Cond_order_d N P Q P)
    (prod : N.IsCartesianProduct I Y w H) (words : Fseq_space_d I w Y F)
    (pos : Tree_d (M := N) F T) (neg : Tree_d (M := N) F S)
    (outside : Cr_force_cover_d (M := D) (i.map P) (i.map Q) (i.map w)
      (i.map Y) (i.map F) (i.map T) (i.map S)) :
    Cr_force_cover_d (M := N) P Q w Y F T S := by
  obtain ⟨enum,onto⟩ := count
  have O := image_cond_order_l (ZF.modelsKP Z) ZD.1 i.map i.inj i.full ord
  intro b hb ne
  let a : Fin 5 → N.Domain := fun l => [w,Y,F,T,S].get l
  obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun l : Fin 5 =>
    (zf_check_l N Z hb (a l)).imp fun _ h => h.1)
  let ξ : Env N 5 := ⟨τ,fun _ => b⟩
  refine ⟨τ,check,Classical.byContradiction fun no => ?_⟩
  have names l : Name_d N P (τ l) := check_name_l N (check_range_l N Z) hb (check l)
  obtain ⟨q,hq,qn⟩ := regular_neg_witness_l
    (forces_closed_regular_l ord Z cr_tree_total_m cr_tree_total_m_freeClosed ξ names) hb ne no
  obtain ⟨G,g,gq⟩ := internal_generic_l O enum onto (i.mem.mpr hq.1)
    (fun eq => hq.2.1 (i.inj eq))
  have h := g.ground_pull_l (ZF.modelsKP Z) ZD.1 i.map i.inj i.full
  let E := extension_l D ZD (i.map P) (i.map Q) (i.map P) G
  let ZE := preserves_zf_l O ZD g
  let L := extension_l N Z P Q P (G ∘ i.map)
  let CL := preserves_zfc_l ord C h
  let ZL := ZFC.models_zf_l CL
  obtain ⟨e,ck,fe,ei⟩ := check_map_l O ZD g gq
  have eg x := (gval_check_map_l O ZD g gq e ck x (e x)).mpr rfl
  obtain ⟨U,read,_⟩ := g.value_set_l ZD O e eg
  let f := e ∘ i.map
  have full x y : E.mem y (f x) ↔ ∃ z, N.mem z x ∧ f z = y := by
    refine (fe _ _).trans ⟨?_,?_⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (i.full x _).mp ht
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,i.mem.mpr hz,rfl⟩
  have filter y : E.mem y U ↔ ∃ p, (G ∘ i.map) p ∧ f p = y := by
    refine (read y).trans ⟨?_,?_⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨p,_,rfl⟩ := (i.full P t).mp (g.proper t ht).1
      exact ⟨p,ht,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨i.map p,hp,rfl⟩
  obtain ⟨j,ji,jf,comm⟩ := RankTransfer.realize Z ZE ord h f (ei.comp i.inj) full filter wf
  have gb : (G ∘ i.map) b := h.upward q b gq hb hq.2.2
  obtain ⟨k,kc,kf,ki⟩ := check_map_l ord Z h gb
  have kg t := (gval_check_map_l ord Z h gb k kc t (k t)).mpr rfl
  have same t : j (k t) = e (i.map t) := comm t _ (kg t)
  have cov := outside.truth_l CD O g e eg
  have transferred : Cr_tree_total_d ZE
      (fun l => [j (k w),j (k Y),j (k F),j (k T),j (k S)].get l) := by
    have eq : (fun l : Fin 5 => [j (k w),j (k Y),j (k F),j (k T),j (k S)].get l) =
        (fun l => [e (i.map w),e (i.map Y),e (i.map F),e (i.map T),e (i.map S)].get l) :=
      funext (Fin.cases (same w) (Fin.cases (same Y) (Fin.cases (same F)
        (Fin.cases (same T) (Fin.cases (same S) (fun l => l.elim0))))))
    rw [eq]
    exact cov
  have omega := image_omega_kp_l k ki kf Z (ZF.modelsKP ZL) hw
  have down := transferred.reflect_l CL ZE j ji jf omega
    (image_omega_kp_l j ji jf ZL (ZF.modelsKP ZE) omega)
    (image_product_l k ki kf prod) (image_fseq_l Z ZL k ki kf hw omega words)
    (image_tree_l k ki kf pos) (image_tree_l k ki kf neg)
  let η : Env L 5 := ⟨fun l => k (a l),fun _ => k b⟩
  have val l : Qval_d N P Q P (G ∘ i.map) (τ l) (η.bound l) := kc _ _ (check l)
  have eq : η.bound = (fun l => [k w,k Y,k F,k T,k S].get l) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun l => l.elim0))))))
  have sat := (cr_tree_total_sat_l ZL η).mpr (eq.symm ▸ down)
  exact (Formula.satisfies_neg_iff η cr_tree_total_m).mp
    ((forcing_closed_truth_l Z ord h (.neg cr_tree_total_m) cr_tree_total_m_freeClosed ξ η val).mp
      ⟨q,gq,(forces_neg_l Z.1 cr_tree_total_m ξ q).mpr qn⟩) sat

#print axioms force_cover_down
end UltimateL.Sealing
