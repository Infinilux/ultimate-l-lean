import UltimateL_Woodin44ODHodFrame

/-! Single fixed name environment, for all filters and all local points.
The tableau and the source forcing formula do not depend on the branch. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhCjHits (W : N.Models ZF) (p I₀ : N.Domain) (A B : N.Domain → Prop) : Prop :=
  ∀ D, Hb_d p D →
    (∀ i j, N.mem i I₀ → N.mem j I₀ → ∃ k l, N.mem k I₀ ∧ N.mem l I₀ ∧
      GhCjStronger W p k i ∧ GhCjStronger W p l j ∧ Rd_entry_d k l D) →
    ∃ i j, A i ∧ B j ∧ Rd_entry_d i j D

def GhCjSharedSupply (W : N.Models ZF) (e : FullMap N M) (p X I₀ : N.Domain) : Prop :=
  ∀ q, N.mem q I₀ → ∃ H, M.mem (e.map q) H ∧ M.MemberSubset H (e.map I₀) ∧
    GhCjFilt p I₀ W (fun j => M.mem (e.map j) H) ∧ ∀ a, N.mem a X → ∃ F,
      (∀ i, N.mem i F ↔ N.mem i I₀ ∧ ∃ B, GhCjODMin W p B i ∧ N.mem a B) ∧
      GhCjHits W p I₀ (fun i => N.mem i F) (fun i => M.mem (e.map i) H)

noncomputable abbrev ghCjPairFormula (φ : Formula 1 2) (cl : φ.FreeClosed) : Formula 1 4 :=
  ghCjPairQuery_m (ghCjReadSchema φ cl) (.bound 0) (.bound 1) (.bound 2) (.bound 3)

def GhCjFrameRead {p w X I₀ : N.Domain} {hi : Hb_d p I₀} (fr : GhCjHodFrame W p w X I₀ hi)
    (R Q : M.Domain) (φ : Formula 1 4) (ρ : Env (GhCjH W p) 4) : Prop :=
  let f := (ghCjHodMap W p).composed e
  ∀ (A B : M.Domain),
    M.MemberSubset A (e.map I₀) → M.MemberSubset B (e.map I₀) →
    let a := fun i => M.mem (f.map i) A
    let b := fun j => M.mem (f.map j) B
    let G := GhCjPairFilter a b
    Generic_d (GhCjH W p) fr.J₂ fr.S₂ fr.J₂ G → G fr.base →
    ∃ x y, GhCjActivated f fr.Y fr.D a x ∧ GhCjActivated f fr.Y fr.D b y ∧
      ((∃ q, G q ∧ Forces_d (GhCjH W p) fr.J₂ fr.S₂ fr.J₂ φ ρ q) ↔
        M.mem x R ∧ M.mem y R ∧ Rd_entry_d x y Q)

include W Z
theorem gh_cj_frame_read_with_names {p w X I₀ : N.Domain} {hi : Hb_d p I₀}
    (fr : GhCjHodFrame W p w X I₀ hi)
    (ord : ∀ α, M.IsOrdinal α → ∃ v, e.map v=α)
    {R Q : M.Domain} (amb : Baire_d J (e.map w) R) {φ : Formula 1 2} (cl : φ.FreeClosed)
    (rep : GhCjRepresents Z (e.map w) R (e.map p) Q φ) :
    ∃ ρ : Env (GhCjH W p) 4, (∀ t : Term 4, Name_d (GhCjH W p) fr.J₂ (t.eval ρ)) ∧ GhCjFrameRead W e fr R Q (ghCjPairFormula φ cl) ρ := by
  let i := ghCjHodMap W p
  let f := i.composed e
  have fo : ∀ α, M.IsOrdinal α → ∃ v, f.map v=α := by
    intro α oa
    obtain ⟨a,rfl⟩ := ord α oa
    have ao := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mpr oa
    exact ⟨⟨a,ha_ordinal_l W false p ao⟩,rfl⟩
  have ow : f.map fr.omega=e.map w := congrArg e.map fr.omega_eq
  have op : f.map fr.packet=e.map p := congrArg e.map fr.packet_eq
  obtain ⟨ρ,nm,rd⟩ := gh_cj_named_pair_truth_with_names (ghCjWH W p) Z f (p:=fr.packet) (w:=fr.omega) (Q:=Q) fo fr.prod fr.order fr.baseGood
    (ow.symm ▸ amb) cl (by simpa only [ow,op] using rep) fr.Y fr.D
  refine ⟨ρ,nm,?_⟩
  dsimp only [GhCjFrameRead]
  intro A B as bs g gb
  have sub {Y : M.Domain} (s : M.MemberSubset Y (e.map I₀)) {k} (yk : M.mem (f.map k) Y) :
      (GhCjH W p).mem k fr.carrier := by
    have ki : N.mem k.val I₀ := e.mem.mp (s _ yk)
    exact show N.mem k.val fr.carrier.val from fr.carrier_eq.symm ▸ ki
  have covered {Y : M.Domain} (s : M.MemberSubset Y (e.map I₀)) (x) (xY : M.mem x Y) :
      ∃ k, f.map k=x := by
    obtain ⟨a,ai,ax⟩ := (e.full I₀ x).mp (s x xY)
    exact ⟨⟨a,ha_trans_l hi ai⟩,ax⟩
  obtain ⟨H,actual⟩ := gh_cj_product_filter_set (ghCjWH W p) Z f (covered as) (covered bs)
  exact rd _ _ (fun _ => sub as) (fun _ => sub bs) g gb H actual

theorem gh_cj_frame_read_exists {p w X I₀ : N.Domain} {hi : Hb_d p I₀}
    (fr : GhCjHodFrame W p w X I₀ hi)
    (ord : ∀ α, M.IsOrdinal α → ∃ v, e.map v=α)
    {R Q : M.Domain} (amb : Baire_d J (e.map w) R) {φ : Formula 1 2} (cl : φ.FreeClosed)
    (rep : GhCjRepresents Z (e.map w) R (e.map p) Q φ) :
    ∃ ρ : Env (GhCjH W p) 4, GhCjFrameRead W e fr R Q (ghCjPairFormula φ cl) ρ := by
  obtain ⟨ρ,_,rd⟩ := gh_cj_frame_read_with_names W Z e fr ord amb cl rep
  exact ⟨ρ,rd⟩

#print axioms gh_cj_frame_read_exists
end UltimateL.Intro.RankMarker

