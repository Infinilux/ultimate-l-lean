import UltimateL_WoodinDerivedHCSameReals
import UltimateL_Intro_NestedJensen

/-! The actual derived-model seed is the transitive closure of the pair
consisting of the real set and the Hom* family. Its members are reachable
from the pair in finitely many membership steps of uniform bounded depth:
reals are graphs of natural pairs, and the identity real reaches every
natural in the same fixed depth. This fact concerns the internal omega,
even in an externally ill-founded model. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z t
variable {M : Structure.{u}}

private def SeedReach (M : Structure.{u}) (p x : M.Domain) : Nat → Prop
  | 0 => x = p
  | n + 1 => ∃ y, SeedReach M p y n ∧ M.mem x y

private theorem reach_in_transitive {p x F : M.Domain} (tr : M.TransitiveSet F)
    (pin : M.mem p F) {n} (h : SeedReach M p x n) : M.mem x F := by
  induction n generalizing x with
  | zero => exact h.symm ▸ pin
  | succ n ih =>
    obtain ⟨y,hy,xy⟩ := h
    exact tr y (ih hy) x xy

private def DerivedSeedCore (p Γ R w x : M.Domain) : Prop :=
  x = p ∨ M.mem x p ∨ (M.mem x Γ ∨ M.mem x R) ∨
    (∃ r, M.mem r R ∧ M.mem x r) ∨
    (∃ r q, M.mem r R ∧ M.mem q r ∧ M.mem x q) ∨ M.mem x w

private theorem seedCore_set (Z : M.Models ZF) {p Γ R w : M.Domain}
    (pair : Pair_d M p Γ R) :
    ∃ A, ∀ x, M.mem x A ↔ DerivedSeedCore p Γ R w x := by
  let K := ZF.modelsKP Z
  obtain ⟨s,hs⟩ := KP.exists_pair K p p
  obtain ⟨L,u⟩ := KP.exists_union K p
  obtain ⟨Q,q⟩ := KP.exists_union K R
  obtain ⟨F,f⟩ := KP.exists_union K Q
  obtain ⟨A₀,j₀⟩ := KP.exists_unionOfTwo K F w
  obtain ⟨A₁,j₁⟩ := KP.exists_unionOfTwo K Q A₀
  obtain ⟨A₂,j₂⟩ := KP.exists_unionOfTwo K L A₁
  obtain ⟨A₃,j₃⟩ := KP.exists_unionOfTwo K p A₂
  obtain ⟨A₄,j₄⟩ := KP.exists_unionOfTwo K s A₃
  have readL x : M.mem x L ↔ M.mem x Γ ∨ M.mem x R := (u x).trans
    ⟨fun ⟨y,h,b⟩ => ((pair y).mp h).elim (fun e => .inl (e ▸ b)) (fun e => .inr (e ▸ b)),
      fun h => h.elim (fun b => ⟨Γ,(pair Γ).mpr (.inl rfl),b⟩) (fun b => ⟨R,(pair R).mpr (.inr rfl),b⟩)⟩
  have readF x : M.mem x F ↔ ∃ r y, M.mem r R ∧ M.mem y r ∧ M.mem x y := (f x).trans
    ⟨fun ⟨y,hy,hx⟩ => by obtain ⟨r,hr,yr⟩ := (q y).mp hy; exact ⟨r,y,hr,yr,hx⟩,
     fun ⟨r,y,hr,yr,hx⟩ => ⟨y,(q y).mpr ⟨r,hr,yr⟩,hx⟩⟩
  refine ⟨A₄,fun x => ?_⟩
  rw [j₄,j₃,j₂,j₁,j₀,readL,q,readF,hs]
  exact or_congr (⟨fun h => h.elim id id,Or.inl⟩) Iff.rfl

private theorem ordinal_pair_member {w p a b y n : M.Domain}
    (ab : KPair_d M p a b) (aw : M.mem a w) (bw : M.mem b w)
    (yp : M.mem y p) (ny : M.mem n y) : M.mem n w := by
  obtain ⟨s,t,hs,ht,hp⟩ := ab
  rcases (hp y).mp yp with e | e
  · exact ((hs n).mp (e ▸ ny)).symm ▸ aw
  · exact ((ht n).mp (e ▸ ny)).elim (fun j => j.symm ▸ aw) (fun j => j.symm ▸ bw)

private theorem derived_seed_core_mem (Z : M.Models ZF) {p Γ R w S : M.Domain}
    (pair : Pair_d M p Γ R) (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (family : ∀ a, M.mem a Γ → M.MemberSubset a R)
    (tc : Tc_d p S) (x : M.Domain) :
    M.mem x S ↔ DerivedSeedCore p Γ R w x := by
  let K := ZF.modelsKP Z
  have trans : ∀ y, DerivedSeedCore p Γ R w y → ∀ z, M.mem z y → DerivedSeedCore p Γ R w z := by
    intro y hy z hz
    rcases hy with rfl | hp | (aG | aR) | ⟨r,rr,yr⟩ | ⟨r,q,rr,qr,yq⟩ | yw
    · exact .inr (.inl hz)
    · exact .inr (.inr (.inl (((pair y).mp hp).elim (fun e => .inl (e ▸ hz)) (fun e => .inr (e ▸ hz)))))
    · exact .inr (.inr (.inl (.inr (family y aG z hz))))
    · exact .inr (.inr (.inr (.inl ⟨y,aR,hz⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨r,y,rr,yr,hz⟩))))
    · obtain ⟨a,b,hp⟩ := ((real.2 r).mp rr).1.1 q qr
      have hfn := (real.2 r).mp rr
      have aw : M.mem a w := hfn.input_mem_of_pairMember ⟨q,hp,qr⟩
      have bw : M.mem b w := hfn.output_mem_of_pairMember ⟨q,hp,qr⟩
      exact .inr (.inr (.inr (.inr (.inr (ordinal_pair_member hp aw bw yq hz)))))
    · exact .inr (.inr (.inr (.inr (.inr ((real.1.isOrdinal K).transitive y yw z hz)))))
  constructor
  · intro xs
    obtain ⟨A,hA⟩ := seedCore_set Z pair
    apply (hA x).mp
    exact tc.2.2 A (fun y hy z hz => (hA z).mpr (trans y ((hA y).mp hy) z hz))
      ((hA p).mpr (.inl rfl)) x xs
  · intro hx
    have inR := tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
    have inΓ := tc.1 p tc.2.1 Γ ((pair Γ).mpr (.inl rfl))
    rcases hx with rfl | hp | (aG | aR) | ⟨r,rr,xr⟩ | ⟨r,y,rr,yr,xy⟩ | xw
    · exact tc.2.1
    · exact tc.1 p tc.2.1 _ hp
    · exact tc.1 Γ inΓ _ aG
    · exact tc.1 R inR _ aR
    · exact tc.1 r (tc.1 R inR r rr) _ xr
    · exact tc.1 y (tc.1 r (tc.1 R inR r rr) y yr) _ xy
    · obtain ⟨d,hd,_⟩ := ZF.exists_identityBijection Z (kp_pair_l K) w
      have dr := (real.2 d).mpr hd.1
      obtain ⟨_,_,q,qp,qd⟩ := hd.1.2.2 x xw
      obtain ⟨a,b,ha,hb,ab⟩ := qp
      exact tc.1 a (tc.1 q (tc.1 d (tc.1 R inR d dr) q qd) a ((ab a).mpr (.inl rfl)))
        x ((ha x).mpr rfl)

/-- For an actual family of real subsets, the whole true relative seed
can be covered by membership paths of at most five steps. -/
private theorem derived_seed_finite_depth (Z : M.Models ZF) {p Γ R w S : M.Domain}
    (pair : Pair_d M p Γ R) (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (family : ∀ a, M.mem a Γ → M.MemberSubset a R) (tc : Tc_d p S)
    (x : M.Domain) : M.mem x S ↔ ∃ n, n ≤ 5 ∧ SeedReach M p x n := by
  refine ⟨fun h => ?_,fun ⟨_,_,hx⟩ => reach_in_transitive tc.1 tc.2.1 hx⟩
  have pR : M.mem R p := (pair R).mpr (.inr rfl)
  have pΓ : M.mem Γ p := (pair Γ).mpr (.inl rfl)
  rcases (derived_seed_core_mem Z pair real family tc x).mp h with rfl |
    hp | (aG | aR) | ⟨r,rr,xr⟩ | ⟨r,q,rr,qr,xq⟩ | xw
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,p,rfl,hp⟩
  · exact ⟨2,by decide,Γ,⟨p,rfl,pΓ⟩,aG⟩
  · exact ⟨2,by decide,R,⟨p,rfl,pR⟩,aR⟩
  · exact ⟨3,by decide,r,⟨R,⟨p,rfl,pR⟩,rr⟩,xr⟩
  · exact ⟨4,by decide,q,⟨r,⟨R,⟨p,rfl,pR⟩,rr⟩,qr⟩,xq⟩
  · obtain ⟨d,hd,_⟩ := ZF.exists_identityBijection Z (kp_pair_l (ZF.modelsKP Z)) w
    have dr := (real.2 d).mpr hd.1
    obtain ⟨_,_,q,qp,qd⟩ := hd.1.2.2 x xw
    obtain ⟨a,b,ha,hb,ab⟩ := qp
    exact ⟨5,by decide,a,⟨q,⟨d,⟨R,⟨p,rfl,pR⟩,dr⟩,qd⟩,(ab a).mpr (.inl rfl)⟩,
      (ha x).mpr rfl⟩


private theorem seedReach_image {K : Structure.{v}} {D : Structure.{z}} (l : FullMap K D)
    {p x : K.Domain} {n : Nat} (h : SeedReach K p x n) :
    SeedReach D (l.map p) (l.map x) n := by
  induction n generalizing x with
  | zero => exact congrArg l.map h
  | succ n ih =>
    obtain ⟨a,ha,xa⟩ := h
    exact ⟨l.map a,ih ha,l.mem.mpr xa⟩

private theorem seedReach_pull {K : Structure.{v}} {D : Structure.{z}} (l : FullMap K D)
    {p : K.Domain} {x : D.Domain} {n : Nat} (h : SeedReach D (l.map p) x n) :
    ∃ y, l.map y = x ∧ SeedReach K p y n := by
  induction n generalizing x with
  | zero => exact ⟨p,h.symm,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,xa⟩ := h
    obtain ⟨b,rfl,hb⟩ := ih ha
    obtain ⟨y,hy,rfl⟩ := (l.full b x).mp xa
    exact ⟨y,rfl,b,hb,hy⟩

private theorem derived_seed_copy_read {K : Structure.{v}} {D : Structure.{z}}
    (Z : M.Models ZF) (l : FullMap K M) (k : FullMap K D)
    {S p : K.Domain} {Γ R w : M.Domain}
    (pair : Pair_d M (l.map p) Γ R) (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (family : ∀ a, M.mem a Γ → M.MemberSubset a R) (tc : Tc_d (l.map p) (l.map S))
    (x : D.Domain) : D.mem x (k.map S) ↔ ∃ n, n ≤ 5 ∧ SeedReach D (k.map p) x n := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (k.full S x).mp hx
    obtain ⟨n,small,path⟩ := (derived_seed_finite_depth Z pair real family tc _).mp (l.mem.mpr ha)
    obtain ⟨b,e,hb⟩ := seedReach_pull l path
    exact ⟨n,small,seedReach_image k (l.inj e ▸ hb)⟩
  · rintro ⟨n,small,path⟩
    obtain ⟨a,rfl,ha⟩ := seedReach_pull k path
    exact k.mem.mpr (l.mem.mp ((derived_seed_finite_depth Z pair real family tc _).mpr
      ⟨n,small,seedReach_image l ha⟩))

private theorem pull_pair_of_full {K : Structure.{v}} (l : FullMap K M)
    {p x y : K.Domain} (pair : Pair_d M (l.map p) (l.map x) (l.map y)) : Pair_d K p x y :=
  fun b => l.mem.symm.trans ((pair (l.map b)).trans (or_congr l.inj.eq_iff l.inj.eq_iff))

/-- Two images of the actual seed of L(Hom*,ℝ) coincide already on the bounded
comparison. The lower middle model may be ill-founded elsewhere; its common
cut need not model KP. Only the two actual parameter objects have to align. -/
theorem derived_seed_eq_of_bounded_copies
    {K : Structure.{v}} {E : Structure.{z}} {D : Structure.{t}}
    (ZM : M.Models ZF) (ZE : E.Models ZF) (ext : Extensional D)
    (l : FullMap K M) (k : FullMap K D) (e : FullMap E D)
    {S Γ R : K.Domain} {w : M.Domain} {S' Γ' R' w' : E.Domain}
    (lower : UltimateL.Intro.Seed (M:=M) (l.map Γ) (l.map R) (l.map S))
    (upper : UltimateL.Intro.Seed (M:=E) Γ' R' S')
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZM)) w (l.map R))
    (real' : Baire_d (kp_pair_l (ZF.modelsKP ZE)) w' R')
    (family : ∀ a, M.mem a (l.map Γ) → M.MemberSubset a (l.map R))
    (family' : ∀ a, E.mem a Γ' → E.MemberSubset a R')
    (rEq : k.map R = e.map R') (gEq : k.map Γ = e.map Γ') :
    k.map S = e.map S' := by
  obtain ⟨p,pair,tc⟩ := lower
  obtain ⟨p',pair',tc'⟩ := upper
  obtain ⟨q,_,rfl⟩ := (l.full S p).mp tc.2.1
  have pk := image_pair_l k.map k.full (pull_pair_of_full l pair)
  have pe := image_pair_l e.map e.full pair'
  have pq := ext.eq_of_same_members _ _ (fun x => (pk x).trans (by rw [gEq,rEq]; exact (pe x).symm))
  have a := derived_seed_copy_read ZM l k pair real family tc
  have b := derived_seed_copy_read ZE (FullMap.identity E) e pair' real' family' tc'
  exact ext.eq_of_same_members _ _ (fun x => (a x).trans (by rw [pq]; exact (b x).symm))

#print axioms derived_seed_eq_of_bounded_copies
end UltimateL.Intro.WeakCollapse
