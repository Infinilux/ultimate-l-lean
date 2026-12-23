import UltimateL_WoodinGHUnionSeedMap

/-! A real code for an arbitrary membership graph in the smaller model, read using the ambient clocks. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)


set_predicate GhUnionEntry / ghUnionEntry_m (w R l h T F p) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhFixedSplit(w,l,h,p,a,b) ∧ GhRankLt(T,F,a,b)⟫

theorem ghUnionEntry_delta {n} (w R l h T F p : Term n) :
    (ghUnionEntry_m w R l h T F p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ghFixedSplit_delta ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))))))

set_option maxHeartbeats 2700000 in
theorem gh_union_entry_image {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    {v r : N.Domain} (up : Baire_d J (e.map v) (e.map r)) (X G : N.Domain) :
    ∃ Y : N.Domain, M.MemberSubset (e.map Y) (e.map r) ∧
      ∀ p a b, M.mem p (e.map r) → M.mem a (e.map r) → M.mem b (e.map r) →
        GhSplit Z (e.map v) p a b → (M.mem p (e.map Y) ↔ GhRankLt (M:=M) (e.map X) (e.map G) a b) := by
  obtain ⟨l,h,clock⟩ := gh_image_clock Z e up
  obtainₛ Y,law := ⟪p ∈ r | GhUnionEntry(v,r,l,h,X,G,p)⟫
  have equiv z : GhUnionEntry (M:=N) v r l h X G z ↔
      GhUnionEntry (M:=M) (e.map v) (e.map r) (e.map l) (e.map h) (e.map X) (e.map G) (e.map z) := by
    let ρ : Env N 7 := ⟨fun j => [v,r,l,h,X,G,z].get j,fun _ => z⟩
    have img := delta0_image_l e.map e.inj e.full
      (ghUnionEntry_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)) ρ
    rw [ghUnionEntry_sat_l W.1,ghUnionEntry_sat_l Z.1] at img
    exact img
  refine ⟨Y,?_,?_⟩
  · intro p py
    obtain ⟨z,zy,rfl⟩ := (e.full Y _).mp py
    exact e.mem.mpr ((law _).mp zy).1
  intro p a b pr ar br split
  obtain ⟨z,zr,rfl⟩ := (e.full r _).mp pr
  rw [e.mem,law,and_iff_right zr,equiv]
  constructor
  · rintro ⟨x,xr,y,yr,s,cmp⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z up.1 split ((gh_fixed_split Z up clock pr xr yr).mp s)
    exact cmp
  exact fun cmp => ⟨a,ar,b,br,(gh_fixed_split Z up clock pr ar br).mpr split,cmp⟩

include real seed in
theorem gh_union_entry_in_seed (ts : La_d S T) (fs : La_d S F) :
    ∃ Y, La_d S Y ∧ M.MemberSubset Y R ∧
      ∀ p a b, M.mem p R → M.mem a R → M.mem b R → GhSplit Z w p a b →
        (M.mem p Y ↔ GhRankLt (M:=M) T F a b) := by
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let R' := seed.real Z
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive) (r:=R') real
  have ev : e.map v = w := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full rv.1 real.1
  have up : Baire_d J (e.map v) (e.map R') := ev.symm ▸ real
  obtain ⟨Y,yr,law⟩ := gh_union_entry_image Z W e up ⟨T,ts⟩ ⟨F,fs⟩
  rw [ev] at law
  exact ⟨e.map Y,Y.property,yr,law⟩

#print axioms ghUnionEntry_delta
#print axioms gh_union_entry_image
#print axioms gh_union_entry_in_seed
end UltimateL.Intro.RankMarker
