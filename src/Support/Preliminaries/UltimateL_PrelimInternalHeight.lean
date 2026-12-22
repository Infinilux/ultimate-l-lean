import UltimateL_PrelimCutTransfer
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u v w h
variable {M : Structure.{u}} {N : Structure.{v}} {W : Structure.{w}} {D : Structure.{h}}
    {j : M.Domain → N.Domain} {ι : N.Domain → W.Domain}
    {l : M.Domain → D.Domain} {r : W.Domain → D.Domain}
    {ω δ κ : M.Domain}


private theorem bad_set (d : D.Models ZF) (B σ : D.Domain) :
    ∃ Bad, ∀ u, D.mem u Bad ↔ D.mem u B ∧ ∃ y, D.mem y u ∧ Rd_entry_d u y σ := by
  obtainₛ Bad, bad := ⟪u ∈ B | ∃ y ∈ u, Rd_entry_d(u,y,σ)⟫
  exact ⟨Bad, bad⟩

/-- Compare an ordinal with its image using the graph as a set in D.
Only internal foundation is needed, including for externally ill-founded D. -/
theorem internal_ordinal_dominated (m : M.Models KP) (d : D.Models ZF)
    (linj : Function.Injective l)
    (lfull : ∀ a y, D.mem y (l a) ↔ ∃ x, M.mem x a ∧ l x = y)
    (f : M.Domain → D.Domain) (pres : ∀ x y, M.mem x y → D.mem (f x) (f y))
    (graph : ∃ σ : D.Domain, ∀ x y, Rd_entry_d (l x) y σ ↔ y = f x)
    (ord : M.IsOrdinal κ) (fo : D.IsOrdinal (f κ)) :
    l κ = f κ ∨ D.mem (l κ) (f κ) := by
  obtain ⟨σ,hg⟩ := graph
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP d)
    ((KP.kp_ord_image_l m (ZF.modelsKP d) l linj lfull).mp ord) fo with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  obtain ⟨Bad,bad⟩ := bad_set d (l κ) σ
  obtain ⟨x,hx,ex⟩ := (lfull κ _).mp gt
  have fx : D.mem (f x) (l x) := by rw [ex]; exact pres x κ hx
  obtain ⟨u,hu,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP d) (set := Bad)
    ⟨l x,(bad _).mpr ⟨(lfull κ _).mpr ⟨x,hx,rfl⟩,f x,fx,(hg x _).mpr rfl⟩⟩
  obtain ⟨uk,y,yu,uy⟩ := (bad _).mp hu
  obtain ⟨t,tk,rfl⟩ := (lfull κ u).mp uk
  obtain rfl := (hg t y).mp uy
  obtain ⟨a,hat,ae⟩ := (lfull t _).mp yu
  have fa : D.mem (f a) (l a) := by rw [ae]; exact pres a t hat
  exact (min (l a) ((bad _).mpr ⟨(lfull κ _).mpr ⟨a, ord.transitive _ tk _ hat,rfl⟩,
    f a,fa,(hg a _).mpr rfl⟩) ((lfull t _).mpr ⟨a,hat,rfl⟩)).elim
variable (m : M.Models KP) (n : N.Models KP) (Z : W.Models ZF)
    (e : Pe_d (M := M) (N := N) j) (inj : Function.Injective ι)
    (full : ∀ a y, W.mem y (ι a) ↔ ∃ x, N.mem x a ∧ ι x = y)
    {a : Parameters W}
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include m n e inj full in
theorem internal_collapsed_height (data : a.RankData I) (top : ι (j κ) = a.lamPlusPlus)
    (graph : ∃ σ : D.Domain, ∀ x y, Rd_entry_d (l x) y σ ↔ y = r (ι (j x)))
    (d : D.Models ZF)
    (linj : Function.Injective l)
    (lfull : ∀ b y, D.mem y (l b) ↔ ∃ x, M.mem x b ∧ l x = y)
    (rinj : Function.Injective r)
    (rfull : ∀ b y, D.mem y (r b) ↔ ∃ x, W.mem x b ∧ r x = y) :
    (l κ = r a.lamPlusPlus ∨ D.mem (l κ) (r a.lamPlusPlus)) ∧ D.mem (l κ) (r a.theta) := by
  have card := cardinal_of_ambient m n K e inj full (κ := κ)
    (top.symm ▸ data.lamSuccSucc.1)
  have ord := (KP.kp_ord_image_l K (ZF.modelsKP d) r rinj rfull).mp data.lamSuccSucc.1.1
  have cmp := internal_ordinal_dominated m d linj lfull (fun x => r (ι (j x)))
    (fun _ _ h => (KP.kp_mem_image_l r rinj rfull).mpr
      ((KP.kp_mem_image_l ι inj full).mpr ((elementary_mem e).mpr h)))
    graph card.1 (top.symm ▸ ord)
  rw [top] at cmp
  have base := (add_omega_limit I Z data.towerData.omega data.lamSuccSucc.1.1 data.lowSum).1
  have th := data.thetaRegular.isCardinal.1
  have below := (KP.kp_mem_image_l r rinj rfull).mpr
    (th.transitive a.lowHeight data.thetaAbove _ base)
  refine ⟨cmp, ?_⟩
  rcases cmp with eq | lt
  · exact eq.symm ▸ below
  · exact ((KP.kp_ord_image_l K (ZF.modelsKP d) r rinj rfull).mp th).transitive _ below _ lt

end UltimateL.Prelim
