import UltimateL_WoodinGHReadyRealRank
import UltimateL_WoodinGHReadyDiagonal

/-! Duplicate each real rank along an independent real coordinate.
The lifted comparison stays in a plain limit by bounded separation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_ready_pair_delta {n} (a b c d e v : Term n) : (ghCodePair_m a b c d e v).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

theorem gh_ready_pair_onto {w R f g p : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (pr : M.mem p R) :
    ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ GhCodePair w f g x y p := by
  have pf := (real.2 p).mp pr
  obtainₛ a,af,ra := ⟪f ∘ p⟫ via pf,(fn0_function_l K idx.fst)
  obtainₛ b,bf,rb := ⟪g ∘ p⟫ via pf,(fn0_function_l K idx.snd)
  refine ⟨a,(real.2 a).mpr af,b,(real.2 b).mpr bf,fn0_of_function_l K pf,?_⟩
  intro i _ x _ y _ j _ ix iy ij
  obtain ⟨_,k,ik,kx⟩ := (ra i x).mp ix
  obtain ⟨_,l,il,ly⟩ := (rb i y).mp iy
  exact ⟨pf.1.2 i k j ik ij ▸ kx,pf.1.2 i l j il ij ▸ ly⟩

set_predicate GhReadyFirstRank / ghReadyFirstRank_m (w R f g F p i) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,p) ∧ rd_entry0_sat_l(a,i,F)⟫

theorem gh_ready_pair_norm {w R f g η F : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η) :
    ∃ G, M.IsSetFunctionFromTo J G R η ∧ M.IsSetSurjectiveOnto J G R η ∧
      ∀ p i, M.mem p R → (Rd_entry_d p i G ↔ GhReadyFirstRank w R f g F p i) := by
  have fun0 x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  obtainₛ (point) G,gf,get := ⟪p ∈ R ↦ i ∈ η | GhReadyFirstRank(w,R,f,g,F,p,i)⟫ using J
  case value =>
    intro p pr
    obtain ⟨a,ar,b,br,h⟩ := gh_ready_pair_onto Z real idx pr
    obtain ⟨i,ie,ai⟩ := fn.2.2 a ar
    refine ⟨i,ie,⟨a,ar,b,br,h,ai⟩,?_⟩
    rintro j ⟨x,xr,y,yr,h',xj⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fun0 _ ar) (fun0 _ br) (fun0 _ xr) (fun0 _ yr) h h'
    exact fn.1.2 a i j ai xj
  refine ⟨G,gf,?_,fun p i pr => (get p i).trans (and_iff_right pr)⟩
  intro i ie
  obtain ⟨a,ar,ai⟩ := onto i ie
  obtain ⟨p,h⟩ := gh_codePair_exists Z real.1 idx (fun0 _ ar) (fun0 _ ar)
  have pr := (real.2 p).mpr (fn0_function_l K h.1)
  exact ⟨p,pr,(get p i).mpr ⟨pr,a,ar,a,ar,h,ai⟩⟩

set_predicate GhReadyPairCmp / ghReadyPairCmp_m (w R f g C z) in M :=
  ⟪∃ p ∈ R, ∃ q ∈ R, kpair0_sat_l(z,p,q) ∧
    ∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,p) ∧
      ∃ c ∈ R, ∃ d ∈ R, GhCodePair(w,f,g,c,d,q) ∧ rd_entry0_sat_l(a,c,C)⟫

theorem ghReadyPairCmp_delta {n} (w R f g C z : Term n) :
    (ghReadyPairCmp_m w R f g C z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (gh_ready_pair_delta ..)
      (.existsMem _ (.existsMem _ (.conj (gh_ready_pair_delta ..) (rd_entry0_delta_l ..)))))))))

set_option maxHeartbeats 1400000 in
theorem gh_ready_pair_comparison {w R f g η F G C β S T : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (lev : Ja_d (M:=M) S β T) (rt : M.mem R T)
    (ct : M.mem C T)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y))
    (get : ∀ p i, M.mem p R → (Rd_entry_d p i G ↔ GhReadyFirstRank w R f g F p i)) :
    ∃ L, M.mem L T ∧
      ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y L ↔ GhRankLt (M:=M) η G x y) := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  have ft := tr R rt f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gt := tr R rt g ((real.2 g).mpr (fn0_function_l K idx.snd))
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real rud rt
  obtain ⟨X,xt,prod⟩ := rud.exists_l K .prod rt rt rt
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghReadyPairCmp_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ ghReadyPairCmp_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,f,g,C].get i,fun _ => w⟩
  obtain ⟨L,lt,rd⟩ := plain_jensen_limit_separation Z lim trS lev xt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases ft (Fin.cases gt (Fin.cases ct (fun i => i.elim0))))))
  have law z : φ.toUnarySchema.denote ρ z ↔ GhReadyPairCmp w R f g C z := by
    simp only [schema_read,φ,ghReadyPairCmp_sat_l Z.1]
    rfl
  refine ⟨L,lt,fun x y xr yr => ⟨?_,?_⟩⟩
  · rintro ⟨z,zxy,zl⟩
    obtain ⟨p,_,q,_,zpq,a,ar,b,br,ab,c,cr,d,dr,cd,ac⟩ := (law z).mp ((rd z).mp zl).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M zxy zpq
    obtain ⟨i,ie,ai,j,je,cj,ij⟩ := (cmp a c ar cr).mp ac
    exact ⟨i,ie,(get x i xr).mpr ⟨a,ar,b,br,ab,ai⟩,j,je,(get y j yr).mpr ⟨c,cr,d,dr,cd,cj⟩,ij⟩
  · rintro ⟨i,ie,xi,j,je,yj,ij⟩
    obtain ⟨a,ar,b,br,ab,ai⟩ := (get x i xr).mp xi
    obtain ⟨c,cr,d,dr,cd,cj⟩ := (get y j yr).mp yj
    obtain ⟨z,zxy⟩ := J.total x y
    exact ⟨z,zxy,(rd z).mpr ⟨(prod z).mpr ⟨x,y,xr,yr,zxy⟩,(law z).mpr
      ⟨x,xr,y,yr,zxy,a,ar,b,br,ab,c,cr,d,dr,cd,(cmp a c ar cr).mpr ⟨i,ie,ai,j,je,cj,ij⟩⟩⟩⟩

#print axioms gh_ready_pair_onto
#print axioms gh_ready_pair_norm
#print axioms gh_ready_pair_comparison
end UltimateL.Intro.RankMarker
