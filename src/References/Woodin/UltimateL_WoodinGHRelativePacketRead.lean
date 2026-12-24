import UltimateL_WoodinGHBoundedGeneratorCode
import UltimateL_Intro_Ultimate

/-! Genuine parameter-relative ∞-Borel readings. The defining formula
is interpreted in the actual L(P,x), rather than merely using its
ambient truth. Thus the read is absolute for all literal ordinal
packets, including packets not obtained by the external compression
construction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 3000000
private noncomputable def ghLocalPureFormula : Formula 1 2 :=
  ghPureBooleanHit_m (.bound 0) (.bound 1)
private theorem local_pure_closed : ghLocalPureFormula.FreeClosed :=
  ghPureBooleanHit_m_freeClosed _ _ rfl rfl

noncomputable def ghRelativeCodeSchema (φ : Formula 1 2) (hc : φ.FreeClosed) : BinarySchema 1 :=
  ⟨Definitional.ClosedFormula.of_open
    (la_rel_m φ (.bound 2) (Fin.cases (.bound 1) (fun _ => .newest)))
    (la_rel_closed_l φ hc (.bound 2) (Fin.cases (.bound 1) (fun _ => .newest)) rfl
      (Fin.cases rfl (fun _ => rfl)))⟩
noncomputable def ghRelativePureSchema : BinarySchema 1 :=
  ghRelativeCodeSchema ghLocalPureFormula local_pure_closed

set_predicate GhPacketLaRead / ghPacketLaRead_m (P x) in M using Z, K, Z.1 :=
  ⟪∃ b T, (∀ y, y ∈ b ↔ GhEqual(y,P) ∨ GhEqual(y,x)) ∧ tc_sat_l(b,T) ∧
    binary_pred_anchor_l[ghRelativePureSchema] (constₛ(1,T), P, x, T)⟫

theorem gh_packet_la_read_exact {P x T : M.Domain} (s : Seed (M:=M) P x T) :
    GhPacketLaRead (M:=M) P x ↔ GhPureBooleanRead Z P x T s := by
  let D := relativeModel Z T
  let W := la_model_zf_l T Z s.transitive
  let p : D.Domain := ⟨P,s.contains_left Z⟩
  let y : D.Domain := ⟨x,s.contains_right Z⟩
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  let η : Env D 2 := ⟨Fin.cases p (fun _ => y),fun _ => p⟩
  have law : ghRelativePureSchema.denote ρ P x ↔ GhPureBooleanRead Z P x T s := by
    have q := la_rel_sat_l (ZF.models_kpi_l Z) T s.transitive ghLocalPureFormula local_pure_closed η
      ((ρ.push P).push x) (.bound 2) (Fin.cases (.bound 1) (fun _ => .newest)) rfl
      (Fin.cases rfl (fun i => (by have h : i = 0 := Fin.ext (by omega); subst i; rfl)))
    simpa only [ghRelativePureSchema,ghRelativeCodeSchema,schema_eval] using q.trans (by
      simp only [ghLocalPureFormula,ghPureBooleanHit_sat_l W]
      rfl)
  constructor
  · rintro ⟨b,T',pair,tc,h⟩
    have eq := (show Seed (M:=M) P x T' from ⟨b,pair,tc⟩).unique Z s
    subst T'
    exact law.mp (by exact h)
  · intro yes
    obtain ⟨b,pair,tc⟩ := s
    exact ⟨b,T,pair,tc,law.mpr yes⟩

/-- Full ordinal inner maps give exactly the same relative Jensen
hierarchy of a common seed, not just an inclusion. -/
theorem gh_relative_seed_exact_formula {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (ontoOrd : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a)
    {S : N.Domain}
    {n : Nat} (φ : Formula 1 n) (ρ : Env (relativeModel W S) n) :
    ∃ j : (relativeModel W S).Domain → (relativeModel Z (e.map S)).Domain,
      (∀ q, (j q).val = e.map q.val) ∧
      (Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l j ρ) φ) := by
  let H := relativeModel W S
  let L := relativeModel Z (e.map S)
  have up (a : H.Domain) : La_d (e.map S) (e.map a.val) := by
    obtain ⟨β,Y,⟨bo,by'⟩,ay⟩ := a.property
    exact ⟨e.map β,e.map Y,⟨(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp bo,
      ja_value_image_l e.map e.inj e.full by'⟩,e.mem.mpr ay⟩
  let j : H.Domain → L.Domain := fun a => ⟨e.map a.val,up a⟩
  have onto : Function.Surjective j := by
    intro y
    obtain ⟨β,V,⟨bo,bv⟩,yv⟩ := y.property
    obtain ⟨b,rfl⟩ := ontoOrd β bo
    have bb := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr bo
    obtain ⟨U,bu⟩ := ja_value_exists_l S (ZF.models_kpi_l W) b
    have eq := ja_value_unique_l (e.map S) (ZF.models_kpi_l Z)
      (ja_value_image_l e.map e.inj e.full bu) bv
    obtain ⟨x,xu,ex⟩ := (e.full U y.val).mp (eq.symm ▸ yv)
    exact ⟨⟨x,b,U,⟨bb,bu⟩,xu⟩,Subtype.ext ex⟩
  exact ⟨j,fun _ => rfl,formula_image_l j onto (fun x y => e.mem.symm) φ ρ⟩

include Z in
theorem gh_packet_la_read_absolute {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (ontoOrd : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a)
    {P x : N.Domain} :
    GhPacketLaRead (M:=N) P x ↔ GhPacketLaRead (M:=M) (e.map P) (e.map x) := by
  obtain ⟨T,s⟩ := seed_exists W P x
  let A := relativeModel W T
  let B := relativeModel Z (e.map T)
  have moved := s.image Z W ⟨e.inj,e.full,ontoOrd⟩
  let p : A.Domain := ⟨P,s.contains_left W⟩
  let y : A.Domain := ⟨x,s.contains_right W⟩
  let v : Env A 2 := ⟨Fin.cases p (fun _ => y),fun _ => p⟩
  let p' : B.Domain := ⟨e.map P,moved.contains_left Z⟩
  let y' : B.Domain := ⟨e.map x,moved.contains_right Z⟩
  let u : Env B 2 := ⟨Fin.cases p' (fun _ => y'),fun _ => p'⟩
  obtain ⟨j,map,truth⟩ := gh_relative_seed_exact_formula Z W e ontoOrd ghLocalPureFormula v
  have eq : image_env_l j v = u := by
    rw [image_env_l,Env.mk.injEq]
    exact ⟨funext (Fin.cases (Subtype.ext (map p)) (fun i => by have h : i = 0 := Fin.ext (by omega); subst i; exact Subtype.ext (map y))),funext (fun _ => Subtype.ext (map p))⟩
  rw [eq] at truth
  rw [gh_packet_la_read_exact W s,gh_packet_la_read_exact Z moved]
  have hv : Formula.satisfies v ghLocalPureFormula ↔ GhPureBooleanRead W P x T s := by
    exact ghPureBooleanHit_sat_l (la_model_zf_l T W s.transitive) v (.bound 0) (.bound 1)
  have hu : Formula.satisfies u ghLocalPureFormula ↔ GhPureBooleanRead Z (e.map P) (e.map x) (e.map T) moved := by
    exact ghPureBooleanHit_sat_l (la_model_zf_l (e.map T) Z moved.transitive) u (.bound 0) (.bound 1)
  exact hv.symm.trans (truth.trans hu)

#print axioms gh_packet_la_read_exact
#print axioms gh_relative_seed_exact_formula
#print axioms gh_packet_la_read_absolute
end UltimateL.Intro.RankMarker
