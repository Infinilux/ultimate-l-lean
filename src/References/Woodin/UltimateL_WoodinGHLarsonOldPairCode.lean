import UltimateL_WoodinGHLarsonGroundColumns
import UltimateL_WoodinGHLarsonFullCollapseReadback
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingReal

/-! Reindex the old columns in the first extension, but decode their
coded relation without the new indexing function. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel YesMetaZFC.SetTheory.Internal Pmax Pmax.Prep
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M N : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate gh_pair_col_hit_d / gh_pair_col_hit_m (w D Y T x a b) in M :=
  ⟪∃ p ∈ D, kpair0_sat_l(p,a,b) ∧ ∃ z ∈ Y,
    rd_entry0_sat_l(p,z,T) ∧ GhLarsonADCodeCofinal(w,x,z)⟫

include Z in
theorem gh_larson_pair_hit_image (V : N.Models ZF) (e : FullMap M N)
    {w D Y T x a b : M.Domain} :
    gh_pair_col_hit_d w D Y T x a b ↔
    gh_pair_col_hit_d (e.map w) (e.map D) (e.map Y) (e.map T) (e.map x) (e.map a) (e.map b) := by
  have entry i z R := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 i z R
  have cf z : GhLarsonADCodeCofinal w x z ↔ GhLarsonADCodeCofinal (e.map w) (e.map x) (e.map z) := by
    constructor
    · intro h n nw
      obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
      obtain ⟨j,jx,ij,jz⟩ := h i iw
      exact ⟨e.map j,e.mem.mpr jx,e.mem.mpr ij,e.mem.mpr jz⟩
    · intro h i iw
      obtain ⟨j,jx,ij,jz⟩ := h (e.map i) (e.mem.mpr iw)
      obtain ⟨k,kx,rfl⟩ := (e.full x j).mp jx
      exact ⟨k,kx,e.mem.mp ij,e.mem.mp jz⟩
  constructor
  · rintro ⟨p,pD,pab,z,zY,pz,hit⟩
    exact ⟨e.map p,e.mem.mpr pD,image_kpair_l e.map e.full pab,
      e.map z,e.mem.mpr zY,(entry p z T).mp pz,(cf z).mp hit⟩
  · rintro ⟨p,pD,pab,z,zY,pz,hit⟩
    obtain ⟨p',pp,rfl⟩ := (e.full D p).mp pD
    obtain ⟨z',zz,rfl⟩ := (e.full Y z).mp zY
    have ppair := (image_kpair_iff_l (ZF.modelsKP Z) V.1 e.map e.inj e.full).mpr pab
    exact ⟨p',pp,ppair,z',zz,(entry p' z' T).mpr pz,(cf z').mpr hit⟩

include Z in
theorem gh_larson_decode_old_pairs (V : N.Models ZF) (e : FullMap M N)
    {w A D Y T x : M.Domain} {W : N.Domain}
    (typed : N.IsSetRelationOn (kp_pair_l (ZF.modelsKP V)) W (e.map A))
    (hits : ∀ a b, N.mem a (e.map A) → N.mem b (e.map A) →
      (Rd_entry_d a b W ↔ gh_pair_col_hit_d (e.map w) (e.map D) (e.map Y) (e.map T) (e.map x) a b)) :
    ∃ W₀, e.map W₀ = W ∧ M.IsSetRelationOn J W₀ A := by
  let I := kp_pair_l (ZF.modelsKP V)
  obtainₛ W₀,rel,read := ⟪a,b ∈ A | gh_pair_col_hit_d(w,D,Y,T,x,a,b)⟫ using J
  have relQ : N.IsSetRelation I (e.map W₀) := fun p hp => by
    obtain ⟨q,hq,rfl⟩ := (e.full W₀ p).mp hp
    obtain ⟨a,b,ab⟩ := rel.1 q hq
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full ab⟩
  refine ⟨W₀,relQ.eq_of_pairMember_iff V.1 typed.1 ?_,rel⟩
  intro a b
  constructor
  · intro ab
    obtain ⟨i,j,ij,rfl,rfl⟩ := (image_entries_l e.map e.full rel.1 a b).mp ab
    obtain ⟨ia,ja,yes⟩ := (read i j).mp ij
    exact (hits _ _ (e.mem.mpr ia) (e.mem.mpr ja)).mpr ((gh_larson_pair_hit_image Z V e).mp yes)
  · intro ab
    obtain ⟨i,ia,rfl⟩ := (e.full A a).mp (typed.2 a b ab).1
    obtain ⟨j,ja,rfl⟩ := (e.full A b).mp (typed.2 (e.map i) b ab).2
    have hp := (hits _ _ (e.mem.mpr ia) (e.mem.mpr ja)).mp ab
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 i j W₀).mp
       ((read i j).mpr ⟨ia,ja,(gh_larson_pair_hit_image Z V e).mpr hp⟩)

include Z in
theorem gh_larson_reindex_pair_read {w κ A D Y T x C T' B W : M.Domain}
    (pairs : M.IsCartesianProduct J D A A) (chart : M.IsSetBijectionFromTo J C κ D)
    (old : M.IsSetFunctionFromTo J T D Y)
    (comp : ∀ i z, Rd_entry_d i z T' ↔ ∃ p, Rd_entry_d i p C ∧ Rd_entry_d p z T)
    (selector : ∀ i p, Rd_entry_d i p C → (M.mem i B ↔ M.mem p W))
    (code : Co_code_real_d w B T' x) :
    ∀ a b, M.mem a A → M.mem b A → (Rd_entry_d a b W ↔ gh_pair_col_hit_d w D Y T x a b) := by
  intro a b aA bA
  constructor
  · rintro ⟨p,pab,pW⟩
    have pD := (pairs p).mpr ⟨a,aA,b,bA,pab⟩
    obtain ⟨i,_,ip⟩ := chart.2 p pD
    obtain ⟨z,zY,pz⟩ := old.2.2 p pD
    exact ⟨p,pD,pab,z,zY,pz,(code.2 i z ((comp i z).mpr ⟨p,ip,pz⟩)).mp ((selector i p ip).mpr pW)⟩
  · rintro ⟨p,pD,pab,z,_,pz,hit⟩
    obtain ⟨i,_,ip⟩ := chart.2 p pD
    exact ⟨p,pab,(selector i p ip).mp ((code.2 i z ((comp i z).mpr ⟨p,ip,pz⟩)).mpr hit)⟩

include Z in
theorem gh_larson_pair_code_in_ambient (V : N.Models ZF) (e : FullMap M N)
    {w A D Y T x W : M.Domain}
    (hits : ∀ a b, M.mem a A → M.mem b A →
      (Rd_entry_d a b W ↔ gh_pair_col_hit_d w D Y T x a b)) :
    ∀ a b, N.mem a (e.map A) → N.mem b (e.map A) →
      (Rd_entry_d a b (e.map W) ↔ gh_pair_col_hit_d (e.map w) (e.map D) (e.map Y) (e.map T) (e.map x) a b) := by
  intro a b ha hb
  obtain ⟨a',aa,rfl⟩ := (e.full A a).mp ha
  obtain ⟨b',bb,rfl⟩ := (e.full A b).mp hb
  exact ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 a' b' W).symm.trans
    ((hits a' b' aa bb).trans (gh_larson_pair_hit_image Z V e)))

#print axioms gh_larson_pair_hit_image
#print axioms gh_larson_decode_old_pairs
#print axioms gh_larson_reindex_pair_read
#print axioms gh_larson_pair_code_in_ambient
end UltimateL.Intro.RankMarker
