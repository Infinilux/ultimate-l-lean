import UltimateL_WoodinGHCodedMeasureValidity
import YesMetaZFC.SetTheory.KP.Kuratowski

/-! The actual powerset reconstruction used by GH Lemma 9.2.
Feed in a single bounded Moschovakis subset-reading relation with
all its real codes in the collapsed model. Its decoded rows form the
ambient powerset of an ordinal-injected carrier, already in that
model. This applies to KP: Power Set need not hold globally. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
open UltimateL.Sealing
universe u v
variable {K : Structure.{u}} {M : Structure.{v}}
variable (k : K.Models KP) (Z : M.Models ZF) (e : FullMap K M)
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private set_predicate GHDecodedCarrierSubset_d / ghDecodedCarrierSubset_m (D η f G r A) in K :=
  ⟪A ⊆ D ∧ ∀ x ∈ D, x ∈ A ↔
    ∃ i ∈ η, rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(r,i,G)⟫

private theorem ghDecodedCarrierSubset_delta_l {n} (D η f G r A : Term n) :
    (ghDecodedCarrierSubset_m D η f G r A).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem _ _)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

include k Z in
/-- The range of one coded real-indexed decoding relation is the true
power set, both internally and externally. The ambient surjectivity
clause applies to the **same** real-indexed relation in the collapsed
model; no inner power set is an input. -/
theorem gh_actual_coded_carrier_powerset {D η f G R : K.Domain}
    (fF : K.IsSetInjectionFromTo I f D η)
    (codes : ∀ S, M.MemberSubset S (e.map η) →
      ∃ r, M.mem r (e.map R) ∧ ∀ i, M.mem i (e.map η) →
        (M.mem i S ↔ Rd_entry_d r i (e.map G))) :
    ∃ P : K.Domain, K.IsPowerSetOf P D ∧ M.IsPowerSetOf (e.map P) (e.map D) := by
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ ghDecodedCarrierSubset_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ ghDecodedCarrierSubset_delta_l .. }
  let ρ : Env K 4 := ⟨fun i => [D,η,f,G].get i,fun _ => D⟩
  have den r a : φ.toBinarySchema.denote ρ r a ↔ GHDecodedCarrierSubset_d D η f G r a := by
    simp only [schema_eval,φ,ghDecodedCarrierSubset_sat_l k.1]
    rfl
  have one (r : K.Domain) : ∃ A, GHDecodedCarrierSubset_d D η f G r A := by
    obtainₛ A, law := ⟪x ∈ D | ∃ i ∈ η, rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(r,i,G)⟫ via₀ k
    exact ⟨A,fun x hx => ((law x).mp hx).1,
      fun x hx => (law x).trans (and_iff_right hx)⟩
  obtain ⟨P,p⟩ := KP.d0_image_l k φ ρ R
    (fun r _ => (one r).imp fun A a => (den r A).mpr a)
    (fun r _ a b ha hb => by
      obtain ⟨ad,ar⟩ := (den r a).mp ha
      obtain ⟨bd,br⟩ := (den r b).mp hb
      exact k.1.eq_of_same_members a b fun x =>
        ⟨fun xa => (br x (ad x xa)).mpr ((ar x (ad x xa)).mp xa),
          fun xb => (ar x (bd x xb)).mpr ((br x (bd x xb)).mp xb)⟩)
  have read a : K.mem a P ↔ ∃ r, K.mem r R ∧ GHDecodedCarrierSubset_d D η f G r a :=
    (p a).trans (exists_congr fun r => and_congr_right fun _ => den r a)
  have comp {a b : K.Domain} :=
    image_subset_iff_l e.map e.inj e.full (a := a) (b := b)
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have pow : M.IsPowerSetOf (e.map P) (e.map D) := by
    intro A
    constructor
    · intro AP
      obtain ⟨a,pa,rfl⟩ := (e.full P A).mp AP
      obtain ⟨r,hr,ad,_⟩ := (read a).mp pa
      exact comp.mpr ad
    · intro ad
      let G' := e.map f
      obtainₛ B, b := ⟪i ∈ (e.map η) | ∃ x ∈ A, rd_entry0_sat_l(x,i,G')⟫ using J
      obtain ⟨r,rR,code⟩ := codes B (fun i hi => ((b i).mp hi).1)
      obtain ⟨r₀,inR,rfl⟩ := (e.full R r).mp rR
      obtain ⟨a,small,row⟩ := one r₀
      have eq : e.map a = A := Z.1.eq_of_same_members _ _ fun y => by
        constructor
        · intro ay
          obtain ⟨x,xa,rfl⟩ := (e.full a y).mp ay
          obtain ⟨i,iη,xi,ri⟩ := (row x (small x xa)).mp xa
          have ib := (code (e.map i) (e.mem.mpr iη)).mpr ((edge r₀ i G).mp ri)
          obtain ⟨_,v,va,vi⟩ := (b (e.map i)).mp ib
          obtain ⟨v',_,rfl⟩ := (e.full D v).mp (ad v va)
          exact fF.2 x v' i xi ((edge v' i f).mpr vi) ▸ va
        · intro yA
          obtain ⟨x,xd,rfl⟩ := (e.full D y).mp (ad y yA)
          obtain ⟨i,iη,xi⟩ := fF.1.2.2 x xd
          have ib := (b (e.map i)).mpr ⟨e.mem.mpr iη,e.map x,yA,(edge x i f).mp xi⟩
          have ri := (edge r₀ i G).mpr ((code (e.map i) (e.mem.mpr iη)).mp ib)
          exact e.mem.mpr ((row x xd).mpr ⟨i,iη,xi,ri⟩)
      exact (e.full P A).mpr ⟨a,(read a).mpr ⟨r₀,inR,small,row⟩,eq⟩
  exact ⟨P,fun a => e.mem.symm.trans ((pow (e.map a)).trans comp),pow⟩

include k Z in
/-- Recover genuine measurehood directly from the bounded real coding
input and the coded ultrafilter, without assuming an internal power
set or a separate ambient subset-capture hypothesis. The coded
ultrafilter need not contain any chosen code for the power set. -/
theorem gh_ambient_ultrafilter_of_coded_real_decoder {D η f G R U : K.Domain}
    (fF : K.IsSetInjectionFromTo I f D η)
    (codes : ∀ S, M.MemberSubset S (e.map η) →
      ∃ r, M.mem r (e.map R) ∧ ∀ i, M.mem i (e.map η) →
        (M.mem i S ↔ Rd_entry_d r i (e.map G)))
    (ultra : Maximal_d (ℳ := K) D U) :
    Maximal_d (ℳ := M) (e.map D) (e.map U) := by
  obtain ⟨P,p,q⟩ := gh_actual_coded_carrier_powerset k Z e fF codes
  exact gh_ambient_ultrafilter_of_coded_subsets k Z e p ultra
    (fun A ad => (e.full P A).mp ((q A).mpr ad) |>.imp fun _ h => h.2)

#print axioms gh_actual_coded_carrier_powerset
#print axioms gh_ambient_ultrafilter_of_coded_real_decoder
end UltimateL.Intro.RankMarker
