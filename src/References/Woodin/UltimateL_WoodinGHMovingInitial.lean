import UltimateL_WoodinGHMovingRoot

/-! Transport the whole initialization, including the actual update.
The ordinal list and the resulting assignment are allowed to move. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_option maxHeartbeats 2000000 in
set_predicate GhMovingInit_d / ghMovingInit_m (w V s x g) in M using I :=
  ⟪∃ e n h, (∀ i, ¬i ∈ e) ∧ n ∈ w ∧ Formula.satisfies_isFunctionFromTo_iff(s,n,V) ∧
    Senv_fill_d(w,e,n,s,h) ∧ Senv_update_d(h,e,x,g)⟫
end

section
variable (tr : M.TransitiveSet T) (nt : Nonempty {z // M.mem z T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P₀" => rt_pair_l tr nt Z.1 (gh_rud_pair Z rud)

include hw in
set_option maxHeartbeats 2400000 in
theorem gh_moving_init_read (u X b y v : (N).Domain) (eq : u.val = w) :
    GhMovingInit_d P₀ u X b y v ↔ GhMovingInit_d J w X.val b.val y.val v.val := by
  subst w
  have fn := rt_function_from_l tr nt Z.1 (KP.exists_pair K) (gh_rud_pair Z rud)
  have fill := gh_rud_fill Z tr nt rud
  have up := gh_rud_update Z tr nt rud
  constructor
  · rintro ⟨e,n,h,zero,nw,par,hf,hg⟩
    exact ⟨e.val,n.val,h.val,fun i ie => zero ⟨i,tr e.val e.property i ie⟩ ie,nw,
      (fn b n X).mp par,(fill u e n b h).mp hf,(up h e y v).mp hg⟩
  rintro ⟨e,n,h,zero,nw,par,hf,hg⟩
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have eo := Z.1.eq_of_same_members e o fun i => iff_of_false (zero i) (empty i)
  have et := tr u.val u.property e (eo.symm ▸ ow)
  have nn := tr u.val u.property n nw
  have ht := gh_short_fill Z hw rud u.property nn et b.property nw par hf
  exact ⟨⟨e,et⟩,⟨n,nn⟩,⟨h,ht⟩,fun i => zero i.val,nw,(fn b _ X).mpr par,
    (fill u _ _ b _).mpr hf,(up _ _ y v).mpr hg⟩
end

variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

include hw map rc tt rt in
set_option maxHeartbeats 3200000 in
theorem gh_moving_init_image (ww : Rd_entry_d w w f) (vw : Rd_entry_d V W f)
    (ss : Rd_entry_d s s' f) (xx : Rd_entry_d x x f) (gg : Rd_entry_d g g' f) :
    GhMovingInit_d J w V s x g ↔ GhMovingInit_d J w W s' x g' := by
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have dom {i o : M.Domain} (io : Rd_entry_d i o f) := fn.input_mem_of_pairMember io
  have ran {i o : M.Domain} (io : Rd_entry_d i o f) := fn.output_mem_of_pairMember io
  let n : Nonempty {i // M.mem i C} := ⟨⟨w,dom ww⟩⟩
  let h : Nonempty {i // M.mem i T} := ⟨⟨w,ran ww⟩⟩
  let η : Env (rt_model_l C n) 5 :=
    ⟨fun i => [⟨w,dom ww⟩,⟨V,dom vw⟩,⟨s,dom ss⟩,⟨x,dom xx⟩,⟨g,dom gg⟩].get i,fun _ => ⟨w,dom ww⟩⟩
  let ρ : Env (rt_model_l T h) 5 :=
    ⟨fun i => [⟨w,ran ww⟩,⟨W,ran vw⟩,⟨s',ran ss⟩,⟨x,ran xx⟩,⟨g',ran gg⟩].get i,fun _ => ⟨w,ran ww⟩⟩
  let ψ : Formula 1 5 := ghMovingInit_m (𝒞:=kpair_convention_l) .newest (.bound 1)
    (.bound 2) (.bound 3) (.bound 4)
  have closed : ψ.FreeClosed := ghMovingInit_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have law := gh_hull_agree Z hw map n h ψ closed η ρ (Fin.cases ww (Fin.cases vw
    (Fin.cases ss (Fin.cases xx (Fin.cases gg (fun i => i.elim0))))))
  have left := (ghMovingInit_sat_l (rt_pair_l map.1 n Z.1 (gh_rud_pair Z rc))
    (rt_model_ext_l Z.1 map.1 n) η .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).trans
      (gh_moving_init_read Z hw map.1 n rc _ _ _ _ _ rfl)
  have right := (ghMovingInit_sat_l (rt_pair_l tt h Z.1 (gh_rud_pair Z rt))
    (rt_model_ext_l Z.1 tt h) ρ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).trans
      (gh_moving_init_read Z hw tt h rt _ _ _ _ _ rfl)
  exact left.symm.trans (law.trans right)

#print axioms gh_moving_init_read
#print axioms gh_moving_init_image
end UltimateL.Intro.RankMarker
