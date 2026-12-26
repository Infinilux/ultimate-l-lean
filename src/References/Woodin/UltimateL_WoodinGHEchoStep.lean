import UltimateL_WoodinGHEchoSyntax

/-! Read the elementary extension in HC. Containment of the old
model as an element and the elementary map are separate requirements. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (ne : Nonempty {z // M.mem z H})
local_alias "N" => rt_model_l H ne

include dc real hc in
set_option maxHeartbeats 2500000 in
theorem gh_echo_step_read (η : Env N 10) (eq : (η.bound 7).val = w)
    (wb : M.mem w (η.bound 5).val) :
    Formula.satisfies η (ghEchoStep fixed) ↔
      GhEchoArrow Z fixed w (η.bound 8).val (η.bound 6).val (η.bound 5).val (η.bound 4).val
        (η.bound 3).val (η.bound 2).val (η.bound 1).val (η.bound 0).val := by
  let ρ := image_env_l (M:=N) (N:=M) Subtype.val η
  have trans := gh_hc_space_transitive hc
  have core := (rt_model_delta_l trans ne
    (gh_echo_shape_delta (.bound 7) (.bound 8) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest) η).trans
    (ghEchoShape_sat_l Z ρ _ _ _ _ _ _ _ _ _)
  have shift := (rt_model_delta_l trans ne
    (gh_echo_shift_delta fixed (.bound 3) (.bound 4) (.bound 1)) η).trans
    (gh_echo_shift_read Z ρ fixed _ _ _)
  have check (wc : M.mem w (η.bound 2).val) :=
    gh_echo_check Z dc hc real ne (η.bound 7) (η.bound 5) (η.bound 2) (η.bound 0) eq wb wc
      η (.bound 7) (.bound 5) (.bound 2) .newest rfl rfl rfl rfl
  subst w
  rw [ghEchoStep,Formula.satisfies_conj_iff,Formula.satisfies_conj_iff,core,shift]
  constructor
  · rintro ⟨⟨tc,bc,ac,os,rs,xx,ww,aa,keep⟩,mov,el⟩
    exact ⟨tc,bc,ac,os,mov,(check (tc _ bc _ wb)).mp el,rs,xx,ww,aa,keep⟩
  rintro ⟨tc,bc,ac,os,mov,el,rs,xx,ww,aa,keep⟩
  exact ⟨⟨tc,bc,ac,os,rs,xx,ww,aa,keep⟩,mov,(check (tc _ bc _ wb)).mpr el⟩

include dc real hc in
set_option maxHeartbeats 1800000 in
theorem gh_echo_tail_read (η : Env N 6) (eq : (η.bound 3).val = w)
    (wb : M.mem w (η.bound 1).val) :
    Formula.satisfies η (ghEchoTail fixed) ↔
      GhEchoMore Z fixed w (η.bound 4).val (η.bound 2).val (η.bound 1).val (η.bound 0).val := by
  have step (b C s f : N.Domain) :=
    gh_echo_step_read Z dc fixed real hc ne ((((η.push b).push C).push s).push f) eq wb
  simp only [ghEchoTail,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff]
  constructor
  · intro ok b bh
    obtain ⟨C,s,f,yes⟩ := ok ⟨b,(hc b).mpr bh⟩
    exact ⟨C.val,s.val,f.val,(hc _).mp C.property,(hc _).mp f.property,
      (step ⟨b,(hc b).mpr bh⟩ C s f).mp yes⟩
  intro ok b
  obtain ⟨C,s,f,ch,fh,adj⟩ := ok b.val ((hc _).mp b.property)
  have sc := (gh_echo_elem_inj Z adj.2.2.2.2.2.1).1.output_mem_of_pairMember adj.2.2.2.2.2.2.1
  have sh := gh_hc_trans C ch s sc
  exact ⟨⟨C,(hc _).mpr ch⟩,⟨s,(hc _).mpr sh⟩,⟨f,(hc _).mpr fh⟩,
    (step b ⟨C,(hc _).mpr ch⟩ ⟨s,(hc _).mpr sh⟩ ⟨f,(hc _).mpr fh⟩).mpr adj⟩

#print axioms gh_echo_step_read
#print axioms gh_echo_tail_read
end UltimateL.Intro.RankMarker
