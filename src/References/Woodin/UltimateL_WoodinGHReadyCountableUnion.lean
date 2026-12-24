import UltimateL_WoodinGHReadySignedTable
import UltimateL_WoodinGHCountedQuery
import UltimateL_WoodinHCPackedAnchor

/-! The union of actual omega-many real sets with one common signed
Wadge bound in a Ready carrier is itself in that carrier. The row
sequence and the choice of signs and names live in the ambient ZF
model. Only their one packed real and the common table are used in
bounded separation over the original carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhReadyPackedUnionAt / ghReadyPackedUnionAt_m (w f g t P R x) in M :=
  ⟪∃ i ∈ w, ∃ c ∈ R, GhPackedRow(w,f,g,t,i,c) ∧ rd_entry0_sat_l(c,x,P)⟫

private theorem ready_packed_union_delta {n} (w f g t P R x : Term n) :
    (ghReadyPackedUnionAt_m w f g t P R x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ghPackedRow_delta ..) (rd_entry0_delta_l ..)))

set_option maxHeartbeats 1300000 in
theorem gh_ready_countable_union_of_common_bound {w R f g A S U B H D : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (bu : M.mem B U)
    (hf : M.IsSetFunctionFromTo J H w U) (ds : M.MemberSubset D R)
    (union : ∀ x, M.mem x D ↔ ∃ i Y, M.mem i w ∧ Rd_entry_d i Y H ∧ M.mem x Y)
    (bound : ∀ i Y, Rd_entry_d i Y H → EitherReduces (M:=M) w R Y B) :
    M.mem D U := by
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
  obtainₛ V,_rel,codes := ⟪i,c ∈ L | i ∈ w ∧ c ∈ R ∧ ∃ Y ∈ U,
    rd_entry0_sat_l(i,Y,H) ∧ (∀ x ∈ R, rd_entry0_sat_l(c,x,P) ↔ x ∈ Y)⟫ using J
  have total i (iw : M.mem i w) : ∃ c, M.mem c R ∧ Rd_entry_d i c V := by
    obtain ⟨Y,yu,iy⟩ := hf.2.2 i iw
    obtain ⟨c,cr,row⟩ := (tab.1 Y).mpr (bound i Y iy)
    exact ⟨c,cr,(codes i c).mpr ⟨(lu i).mpr (.inl iw),(lu c).mpr (.inr cr),iw,cr,Y,yu,iy,row⟩⟩
  obtain ⟨C,cf,pick⟩ := gh_choice_of_dc Z real.1 (baire_nonempty_l J Z real) dc w V
    (fun _ => id) total
  have chosen i c (ic : Rd_entry_d i c C) : ∃ Y, Rd_entry_d i Y H ∧ GhRowRead (M:=M) R P c Y := by
    obtain ⟨_,_,_,_,Y,_,iy,row⟩ := (codes i c).mp (pick i c ic)
    exact ⟨Y,iy,row⟩
  obtain ⟨t,tr',packed⟩ := gh_encode_packed_chart Z real idx cf
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ghReadyPackedUnionAt_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ ready_packed_union_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,f,g,t,P,R].get i,fun _ => w⟩
  obtain ⟨E,eu,cut⟩ := plain_jensen_limit_separation Z lim seed.transitive lev ru φ ρ
    (Fin.cases wu (Fin.cases fu (Fin.cases gu (Fin.cases (tr R ru t tr')
      (Fin.cases pu (Fin.cases ru (fun j => j.elim0)))))))
  have see x : φ.toUnarySchema.denote ρ x ↔ GhReadyPackedUnionAt w f g t P R x := by
    simp only [schema_read,φ,ghReadyPackedUnionAt_sat_l Z.1]
    rfl
  suffices E = D by exact this ▸ eu
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro xe
    obtain ⟨xr,h⟩ := (cut x).mp xe
    obtain ⟨i,iw,c,_,pr,cx⟩ := (see x).mp h
    obtain ⟨Y,iy,row⟩ := chosen i c ((packed i c).mpr ⟨iw,pr⟩)
    exact (union x).mpr ⟨i,Y,iw,iy,(row x xr).mp cx⟩
  · intro xd
    have xr := ds x xd
    obtain ⟨i,Y,iw,iy,xy⟩ := (union x).mp xd
    obtain ⟨c,cr,ic⟩ := cf.2.2 i iw
    obtain ⟨W,iW,row⟩ := chosen i c ic
    obtain rfl := hf.1.2 i Y W iy iW
    exact (cut x).mpr ⟨xr,(see x).mpr ⟨i,iw,c,cr,((packed i c).mp ic).2,(row x xr).mpr xy⟩⟩

#print axioms gh_ready_countable_union_of_common_bound
end UltimateL.Intro.RankMarker
