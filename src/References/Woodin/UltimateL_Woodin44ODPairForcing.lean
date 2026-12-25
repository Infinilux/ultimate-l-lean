import UltimateL_Woodin44ODPacketQuery
import UltimateL_WoodinGHFixedSplit
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! Source-exact two-coordinate forcing query on the original Q.
Interleaving and relative L[P,u]-truth are tested in the actual
generic extension. No equality of its real space with N is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem gh_cj_pack_up {w R z x y : N.Domain} (real : Baire_d I w R) {R₀ : M.Domain} (upper : Baire_d J (e.map w) R₀)
    (zr : N.mem z R) (xr : N.mem x R) (yr : N.mem y R) (split : GhSplit W w z x y) :
    GhSplit Z (e.map w) (e.map z) (e.map x) (e.map y) := by
  obtain ⟨l,h,cl⟩ := gh_clock_exists W real.1
  have clock : GhDigits W w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  have up : GhDigits Z (e.map w) (e.map l) (e.map h) := by
    refine ⟨image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.1,
      image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.2.1,?_,?_⟩
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.1.1.1 i n).mp ent
      exact image_nat_add_l W Z e.map e.inj e.full real.1 (clock.1.input_mem_of_pairMember jv) (cl.left_read _ _ jv)
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.2.1.1.1 i n).mp ent
      obtain ⟨k,kw,add,succ⟩ := cl.right_read _ _ jv
      exact ⟨e.map k,e.mem.mpr kw,image_nat_add_l W Z e.map e.inj e.full real.1 (clock.2.1.input_mem_of_pairMember jv) add,
        image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 succ⟩
  have native := (gh_fixed_split W real clock zr xr yr).mpr split
  let ρ : Env N 6 := ⟨fun j => [w,l,h,z,x,y].get j,fun _ => z⟩
  have upread : GhFixedSplit (e.map w) (e.map l) (e.map h) (e.map z) (e.map x) (e.map y) := by
    apply (ghFixedSplit_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    apply (delta0_image_l e.map e.inj e.full (ghFixedSplit_delta ..) ρ).mp
    exact (ghFixedSplit_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr native
  have lift (a) (ar : N.mem a R) : M.mem (e.map a) R₀ := (upper.2 _).mpr (fn0_function_l (ZF.modelsKP Z) ((rq_fn_image_l W Z e.map e.inj e.full _ _ a).mp (fn0_of_function_l (ZF.modelsKP W) ((real.2 a).mp ar))))
  exact (gh_fixed_split Z upper up (lift _ zr) (lift _ xr) (lift _ yr)).mp upread


variable (ψ : BinarySchema 1)
set_predicate GhCjPairQuery / ghCjPairQuery_m (P w a b) in M using ψ,Z,Z.1,J :=
  ⟪∃ u, fn0_sat_l(w,w,a) ∧ fn0_sat_l(w,w,b) ∧ fn0_sat_l(w,w,u) ∧
    GhSplit(w,u,a,b) ∧ GhCjQuery(P,u)⟫

/-- The representation explicitly refers to the fixed external Q, not
to any substitute relation on codes. This is exactly the assertion
obtained by applying infinity-Borel coding to its interleaved graph. -/
def GhCjRepresents (w R P Q : M.Domain) (φ : Formula 1 2) : Prop :=
  ∀ u a b, M.mem u R → M.mem a R → M.mem b R → GhSplit Z w u a b →
    (GhCjRelativeTruth Z φ P u ↔ Rd_entry_d a b Q)

include Z W
theorem gh_cj_pair_read_exact {w r a b P : N.Domain} {R Q : M.Domain}
    (loc : Baire_d I w r) (amb : Baire_d J (e.map w) R)
    (ord : ∀ α, M.IsOrdinal α → ∃ v, e.map v=α)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (rep : GhCjRepresents Z (e.map w) R (e.map P) Q φ) :
    GhCjPairQuery W (ghCjReadSchema φ cl) P w a b ↔
      M.mem (e.map a) R ∧ M.mem (e.map b) R ∧ Rd_entry_d (e.map a) (e.map b) Q := by
  have isReal (z : N.Domain) : N.mem z r ↔ M.mem (e.map z) R := by
    rw [loc.2,amb.2]
    exact ⟨fun f => fn0_function_l (ZF.modelsKP Z) ((rq_fn_image_l W Z e.map e.inj e.full w w z).mp
      (fn0_of_function_l (ZF.modelsKP W) f)),fun f => fn0_function_l (ZF.modelsKP W)
      ((rq_fn_image_l W Z e.map e.inj e.full w w z).mpr (fn0_of_function_l (ZF.modelsKP Z) f))⟩
  constructor
  · rintro ⟨u,fa,fb,fu,s,h⟩
    have ar := (loc.2 a).mpr (fn0_function_l (ZF.modelsKP W) fa)
    have br := (loc.2 b).mpr (fn0_function_l (ZF.modelsKP W) fb)
    have ur := (loc.2 u).mpr (fn0_function_l (ZF.modelsKP W) fu)
    have s' := gh_cj_pack_up W Z e loc amb ur ar br s
    exact ⟨(isReal a).mp ar,(isReal b).mp br,
      (rep _ _ _ ((isReal u).mp ur) ((isReal a).mp ar) ((isReal b).mp br) s').mp
      ((gh_cj_same_packet_truth Z W e ord φ P u).mp ((gh_cj_packet_query_exact W φ cl P u).mp h))⟩
  · rintro ⟨ra,rb,ab⟩
    have ar := (isReal a).mpr ra
    have br := (isReal b).mpr rb
    obtain ⟨u,ur,s⟩ := gh_split_pair W loc ar br
    have s' := gh_cj_pack_up W Z e loc amb ur ar br s
    have hr := (rep _ _ _ ((isReal u).mp ur) ra rb s').mpr ab
    exact ⟨u,fn0_of_function_l (ZF.modelsKP W) ((loc.2 a).mp ar),
      fn0_of_function_l (ZF.modelsKP W) ((loc.2 b).mp br),
      fn0_of_function_l (ZF.modelsKP W) ((loc.2 u).mp ur),s,(gh_cj_packet_query_exact W φ cl P u).mpr
        ((gh_cj_same_packet_truth Z W e ord φ P u).mpr hr)⟩


/-- The literal ordinary product-forcing formula for the source
equivalence test Q on its two name values.  Only its two closed
ground parameters (the ordinal packet and omega) are declared checked.
If a coordinate does not evaluate to a Baire real, the formula is false. -/
theorem gh_cj_forcing_original_Q
    (ord : ∀ α, M.IsOrdinal α → ∃ v, e.map v=α)
    {P S z p w : N.Domain} {G : N.Domain → Prop} (O : Cond_order_d N P S z)
    (g : Generic_d N P S z G) {H : M.Domain}
    (actual : ∀ y, M.mem y H ↔ ∃ a, G a ∧ e.map a=y)
    {R Q : M.Domain} (real : Baire_d J (e.map w) R)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (rep : GhCjRepresents Z (e.map w) R (e.map p) Q φ) :
    let E := extension_l N W P S z G
    ∃ j : FullMap E M, (∀ a b, Gval_d N P S z G a b → j.map b=e.map a) ∧
      ∀ (ρ : Env N 4) (η : Env E 4),
        (∀ k, Qval_d N P S z G (ρ.bound k) (η.bound k)) →
        Gval_d N P S z G p (η.bound 0) → Gval_d N P S z G w (η.bound 1) →
        ((∃ q, G q ∧ Forces_d N P S z
          (ghCjPairQuery_m (ghCjReadSchema φ cl) (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ q) ↔
          M.mem (j.map (η.bound 2)) R ∧ M.mem (j.map (η.bound 3)) R ∧
          Rd_entry_d (j.map (η.bound 2)) (j.map (η.bound 3)) Q) := by
  let E := extension_l N W P S z G
  let W' := preserves_zf_l O W g
  obtain ⟨j,old,onto,_⟩ := gh_cj_generic_extension_read Z W e ord O g actual
  refine ⟨j,old,?_⟩
  intro ρ η vals chkP chkW
  have pw := old _ _ chkW
  have pp := old _ _ chkP
  obtain ⟨v,vo⟩ := ZF.exists_omega W'
  have vw := (image_omega_kp_l j.map j.inj j.full W' (ZF.modelsKP Z) vo).eq_l Z.1 real.1
  have eq := j.inj (vw.trans pw.symm)
  have omega' : E.IsOmega (η.bound 1) := eq ▸ vo
  obtain ⟨B,Ereal⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP W')) W' omega'
  have A : Baire_d J (j.map (η.bound 1)) R := pw.symm ▸ real
  have rp : GhCjRepresents Z (j.map (η.bound 1)) R (j.map (η.bound 0)) Q φ := by
    simpa only [pp,pw] using rep
  let t := ghCjReadSchema φ cl
  exact (forcing_closed_truth_l W O g (ghCjPairQuery_m t (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (ghCjPairQuery_m_freeClosed t _ _ _ _ rfl rfl rfl rfl) ρ η vals).trans
    ((ghCjPairQuery_sat_l W' t η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).trans
    (gh_cj_pair_read_exact W' Z j Ereal A onto cl rp))
#print axioms gh_cj_forcing_original_Q

#print axioms gh_cj_pair_read_exact
end UltimateL.Intro.RankMarker



