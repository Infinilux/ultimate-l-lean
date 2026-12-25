import UltimateL_WoodinGHReadyCountableUnion
import UltimateL_WoodinGHBoundedWadgeGame

/-! A target omitted by an actual Ready set cannot admit bounded
interpolation on every member of an eventually covering sequence.
The ambient sequence and the target both need not belong to the carrier.
Only the single packed real and its signed table are used in separation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLimSupRow / ghLimSupRow_m (w f g t P R x) in M :=
  ⟪∀ k ∈ w, ∃ i ∈ w, ∃ c ∈ R, k ∈ i ∧ GhPackedRow(w,f,g,t,i,c) ∧ rd_entry0_sat_l(c,x,P)⟫

private theorem limsup_row_delta {n} (w f g t P R x : Term n) :
    (ghLimSupRow_m w f g t P R x).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (.mem _ _)
    (.conj (ghPackedRow_delta ..) (rd_entry0_delta_l ..)))))

/- No hypothesis on whether any Xᵢ is itself in U. -/
set_option maxHeartbeats 1900000 in
theorem gh_ready_limsup_interpolation {w R f g A S U B X T : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (bu : M.mem B U)
    (ts : M.MemberSubset T R)
    (cover : ∀ x, M.mem x R → ∃ k, M.mem k w ∧ ∀ i, M.mem i w → M.mem k i → Rd_entry_d i x X)
    (sep : ∀ i, M.mem i w → ∃ D, EitherReduces (M:=M) w R D B ∧
      ∀ x, M.mem x R → Rd_entry_d i x X → (M.mem x D ↔ M.mem x T)) :
    M.mem T U := by
  obtain ⟨P,_,_,pu,_,_,tab⟩ := gh_ready_signed_table Z real seed tr su ready bu
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr su ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ru := tr S su R rs
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) ru
  have fu := tr R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gu := tr R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtainₛ L,lu := ⟪w ∪ R⟫
  obtainₛ V,_rel,codes := ⟪i,c ∈ L | i ∈ w ∧ c ∈ R ∧ ∀ x ∈ R,
    rd_entry0_sat_l(i,x,X) → (rd_entry0_sat_l(c,x,P) ↔ x ∈ T)⟫ using J
  have total i (iw : M.mem i w) : ∃ c, M.mem c R ∧ Rd_entry_d i c V := by
    obtain ⟨D,red,ok⟩ := sep i iw
    obtain ⟨c,cr,row⟩ := (tab.1 D).mpr red
    exact ⟨c,cr,(codes i c).mpr ⟨(lu i).mpr (.inl iw),(lu c).mpr (.inr cr),iw,cr,
      fun x xr ix => (row x xr).trans (ok x xr ix)⟩⟩
  obtain ⟨C,cf,pick⟩ := gh_choice_of_dc Z real.1 (baire_nonempty_l J Z real) dc w V
    (fun _ => id) total
  have chosen i c (ic : Rd_entry_d i c C) x (xr : M.mem x R) (ix : Rd_entry_d i x X) :
      Rd_entry_d c x P ↔ M.mem x T :=
    ((codes i c).mp (pick i c ic)).2.2.2.2 x xr ix
  obtain ⟨t,tr',packed⟩ := gh_encode_packed_chart Z real idx cf
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ghLimSupRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ limsup_row_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,f,g,t,P,R].get i,fun _ => w⟩
  obtain ⟨E,eu,cut⟩ := plain_jensen_limit_separation Z lim seed.transitive lev ru φ ρ
    (Fin.cases wu (Fin.cases fu (Fin.cases gu (Fin.cases (tr R ru t tr')
      (Fin.cases pu (Fin.cases ru (fun j => j.elim0)))))))
  have see x : φ.toUnarySchema.denote ρ x ↔ GhLimSupRow w f g t P R x := by
    simp only [schema_read,φ,ghLimSupRow_sat_l Z.1]
    rfl
  suffices E = T by exact this ▸ eu
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro xe
    obtain ⟨xr,h⟩ := (cut x).mp xe
    obtain ⟨k,kw,after⟩ := cover x xr
    obtain ⟨i,iw,c,_,ki,pr,cx⟩ := (see x).mp h k kw
    exact (chosen i c ((packed i c).mpr ⟨iw,pr⟩) x xr (after i iw ki)).mp cx
  · intro xt
    have xr := ts x xt
    obtain ⟨k,kw,after⟩ := cover x xr
    refine (cut x).mpr ⟨xr,(see x).mpr ?_⟩
    intro j jw
    have ow := real.1.isOrdinal K
    obtain ⟨i,iw,ji,ki⟩ : ∃ i, M.mem i w ∧ M.mem j i ∧ M.mem k i := by
      rcases KP.ordinal_trichotomy_l K (ow.mem jw) (ow.mem kw) with rfl|jk|kj
      · obtain ⟨i,ji,iw⟩ := real.1.1.2 j jw
        exact ⟨i,iw,ji.predecessor_mem,ji.predecessor_mem⟩
      · obtain ⟨i,ki,iw⟩ := real.1.1.2 k kw
        exact ⟨i,iw,(ki j).mpr (.inl jk),ki.predecessor_mem⟩
      · obtain ⟨i,ji,iw⟩ := real.1.1.2 j jw
        exact ⟨i,iw,ji.predecessor_mem,(ji k).mpr (.inl kj)⟩
    obtain ⟨c,cr,ic⟩ := cf.2.2 i iw
    exact ⟨i,iw,c,cr,ji,((packed i c).mp ic).2,(chosen i c ic x xr (after i iw ki)).mpr xt⟩

/- One fixed bounded piece works for every input in Y.  Y can be Cantor
space; no parameter, T, X, Y, or sequence of ordinals is added to U. -/
set_option maxHeartbeats 1300000 in
theorem gh_omitted_bounded_trace {w R f g A S U B X T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (bu : M.mem B U)
    (ts : M.MemberSubset T R) (miss : ¬ M.mem T U)
    (cover : ∀ x, M.mem x R → ∃ k, M.mem k w ∧ ∀ i, M.mem i w → M.mem k i → Rd_entry_d i x X)
    (Y : M.Domain) :
    ∃ i, M.mem i w ∧ ∃ h, Map (M:=M) w R h ∧ ∀ y, M.mem y R → ∀ x, M.mem x R →
      Rd_entry_d y x h → M.mem y Y → Rd_entry_d i x X ∧ (M.mem x T ↔ ¬ M.mem y B) := by
  apply Classical.byContradiction
  intro no
  apply miss
  apply gh_ready_limsup_interpolation Z real dc idx seed tr su ready bu ts cover
  intro i iw
  obtainₛ Xᵢ,rd := ⟪x ∈ R | rd_entry0_sat_l(i,x,X)⟫
  rcases gh_bounded_wadge_game Z real ad T Xᵢ B Y with ⟨h,mh,hit⟩|⟨D,_,red,agree⟩
  · exact (no ⟨i,iw,h,mh,fun y yr x xr yx yy =>
      ⟨((rd x).mp (hit y yr x xr yx yy).1).2,(hit y yr x xr yx yy).2⟩⟩).elim
  · exact ⟨D,.inl red,fun x xr ix => agree x xr ((rd x).mpr ⟨xr,ix⟩)⟩

#print axioms gh_ready_limsup_interpolation
#print axioms gh_omitted_bounded_trace
end UltimateL.Intro.RankMarker

