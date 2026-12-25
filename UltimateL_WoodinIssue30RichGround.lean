import UltimateL_WoodinIssue30SmallerGround
/-!
# Steel 6.5: the higher small ground contains every old subset of its sets

This is relative power-set closure for the actual inclusion in W,
not for the elementary uncollapse π. It lets us cut arbitrary relation
codes back to a genuine internal ordering of a small poset.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing

def Rich (e : FullMap N M) :=
  ∀ A B, M.MemberSubset B (e.map A) → ∃ b, e.map b = B

theorem link_entry (K : N.Models KP) (ext : Extensional M) (e : FullMap N M)
    (a b R : N.Domain) :
    Entry_d N a b R ↔ Entry_d M (e.map a) (e.map b) (e.map R) := by
  constructor
  · rintro ⟨p,pair,pr⟩
    exact ⟨e.map p,image_kpair_l e.map e.full pair,e.mem.mpr pr⟩
  · rintro ⟨p,pair,pr⟩
    obtain ⟨u,ur,rfl⟩ := (e.full R p).mp pr
    obtain ⟨a',b',h,ea,eb⟩ := image_kpair_pull_l K ext e.map e.inj e.full pair
    obtain rfl := e.inj ea
    obtain rfl := e.inj eb
    exact ⟨u,h,ur⟩

theorem Rich.order (z : N.Models ZFC) (kM : M.Models KP) {e : FullMap N M}
    (rich : Rich e) (Q : N.Domain) (R : M.Domain) :
    ∃ S, ∀ a b, Entry_d N a b S ↔
      N.mem a Q ∧ N.mem b Q ∧ Entry_d M (e.map a) (e.map b) R := by
  have K := ZF.modelsKP (ZFC.models_zf_l z)
  obtainₛ P, prod := ⟪Q × Q⟫ using (kp_pair_l K)
  have big := image_product_l (hEN:=kM.1) (hPN:=KP.exists_pair kM) e.map e.inj e.full prod
  obtain ⟨T,mem⟩ := KP.intersection_exists_d kM (e.map P) R
  obtain ⟨S,rfl⟩ := rich P T (fun x h => ((mem x).mp h).1)
  refine ⟨S,?_⟩
  intro a b
  rw [link_entry K kM.1 e]
  constructor
  · rintro ⟨p,h,ps⟩
    obtain ⟨pp,pr⟩ := (mem p).mp ps
    obtain ⟨x,hx,y,hy,h'⟩ := (big p).mp pp
    obtain ⟨rfl,rfl⟩ := (kp_pair_l kM).injective h h'
    exact ⟨e.mem.mp hx,e.mem.mp hy,p,h,pr⟩
  · rintro ⟨aq,bq,p,h,pr⟩
    exact ⟨p,h,(mem p).mpr ⟨(big p).mpr ⟨e.map a,e.mem.mpr aq,e.map b,e.mem.mpr bq,h⟩,pr⟩⟩

#print axioms Rich.order
end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ) (t : s.stages.Stage)

noncomputable def levelMap : FullMap (s.localGround hw q t) D.left where
  map x := ⟨x.val,D.ground.trans _ t.level.property _ x.property⟩
  inj := fun _ _ e => Subtype.ext (congrArg (fun x : D.left.Domain => x.val) e)
  full := by
    intro a x
    constructor
    · intro h
      exact ⟨⟨x.val,s.transitive_level t _ a.property _ h⟩,h,rfl⟩
    · rintro ⟨u,h,rfl⟩
      exact h

theorem level_rich : Rich (s.levelMap hw q t) := by
  intro A B sub
  let u := (s.levelMap hw q t).map A
  have low : M.mem (s.π u) (s.π t.level) := (s.ground.mem _ _).mp A.property
  have sb : M.MemberSubset B.val u.val := by
    intro z zb
    exact sub ⟨z,D.ground.trans _ B.property _ zb⟩ zb
  have tr : M.MemberSubset (s.π B) (s.π u) := by
    have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) :=
      D.ground.delta_l Z hw φ c d
    have bb : Rd_entry_d (M:=M) B.val (s.π B) D.P := s.gp B
    have uu : Rd_entry_d (M:=M) u.val (s.π u) D.P := s.gp u
    transferₛ from sb via delta using [bb,uu] reading Formula.satisfies_subset_iff
  have e := v_subset_mem_l I (t.actual s.ground q).2 low tr
  exact ⟨⟨B.val,(s.ground.mem B t.level).mpr e⟩,rfl⟩

end SmallFactor
#print axioms SmallFactor.level_rich
end UltimateL.Intro.WeakCollapse.Steel66
