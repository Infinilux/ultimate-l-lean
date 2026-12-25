import UltimateL_WoodinIssue30MoveTable
/-!
# Cofinal late cuts suffice even when the height has countable cofinality

The cover is asymmetric: a real present on the left is represented
by a bounded table on the right. The converse will use the *same*
tail and the inverse of the *same* front isomorphism.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
variable {B M N T : Structure.{0}} (z : B.Models ZF) (Z : M.Models ZF)
  (W : N.Models ZF) (U : T.Models ZF)
  (p : FullMap B M) (q : FullMap B N) (d : FullMap M T) (e : FullMap N T)
  (over : ∀ a, d.map (p.map a) = e.map (q.map a))
  {w Ω : B.Domain} {P R : N.Domain} {f : M.Domain → Prop} {g : N.Domain → Prop}
  {x : T.Domain}
local_alias "k₀" => ZF.modelsKP z
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
local_alias "E" => extension_l N W P R P g

variable {κ : B.Domain}

def Covers (w Ω κ : B.Domain) (f : M.Domain → Prop) (g : N.Domain → Prop) : Prop :=
  ∀ α A P R : B.Domain, B.mem α Ω → B.MemberSubset κ α → Levy z w α A P R →
    let G := cut (q.map P) g
    let L := extension_l N W (q.map P) (q.map R) (q.map P) G
    Generic_d N (q.map P) (q.map R) (q.map P) G ∧
    ∃ (i : FullMap N L) (m : FullMap M L),
      (∀ a, Gval_d N (q.map P) (q.map R) (q.map P) G a (i.map a)) ∧
      (∀ a, m.map (p.map a) = i.map (q.map a)) ∧ Realized m (cut (p.map P) f)

include z in
theorem late (ord : B.IsOrdinal Ω) (kΩ : B.mem κ Ω) {u : B.Domain} (h : B.mem u Ω) :
    ∃ α, B.mem α Ω ∧ B.MemberSubset κ α ∧ B.MemberSubset u α := by
  rcases ord.compare_eq_l z.1 kΩ h with eq|lo|hi
  · subst u
    exact ⟨κ,kΩ,fun _ h => h,fun _ h => h⟩
  · exact ⟨u,h,(ord.mem h).transitive _ lo,fun _ h => h⟩
  · exact ⟨κ,kΩ,fun _ h => h,(ord.mem kΩ).transitive _ hi⟩

theorem included (C : M.Models ZFC) {w α β A P R D Q S : M.Domain}
    (lo : Levy (ZFC.models_zf_l C) w α A P R)
    (hi : Levy (ZFC.models_zf_l C) w β D Q S)
    (hw : M.IsOmega w) (oa : M.IsOrdinal α) (h : M.MemberSubset α β) :
    M.MemberSubset P Q := by
  obtain ⟨_,reg,rule⟩ := Levy.CheckedRows.initial_embedding C lo hi oa h hw
  exact fun a ha => (reg.domain a a ((rule a a).mpr ⟨ha,rfl⟩)).2.2.1

include U over in
theorem move_read (C : M.Models ZFC) (hw : B.IsOmega w)
    (ord : B.IsOrdinal Ω) (kΩ : B.mem κ Ω) (cover : Covers z W p q w Ω κ f g)
    (real : Fn0_d (M:=T) (e.map (q.map w)) (e.map (q.map w)) x)
    (old : OldRead d k f (p.map w) (p.map Ω) x) :
    OldRead e l g (q.map w) (q.map Ω) x := by
  obtain ⟨u,K,H,V,D,h,stand,sq,read⟩ := old
  obtain ⟨v,hv,rfl⟩ := (p.full Ω u).mp h
  obtain ⟨α,ha,ka,va⟩ := late z ord kΩ hv
  obtain ⟨A,P,R,L⟩ := levy_exists z w α
  obtain ⟨gen,i,m,gi,agree,r⟩ := cover α A P R ha ka L
  have sub := included C ((as_standard Z).mp stand) (levy_image z Z p hw L)
    (image_omega_kp_l p.map p.inj p.full z k hw)
    (image_ordinal_l p.map p.inj p.full z.1 (fun _ => KP.mem_minimal_exists_d k) (ord.mem hv))
    ((image_subset_iff_l p.map p.inj p.full).mpr va)
  have eq : cut H (cut (p.map P) f) = cut H f := by
    funext a
    exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub _ h.1,h.2⟩⟩
  have lq := levy_image z W q hw L
  have po := Levy.poset W lq
  have rr := realize_cut (preserves_zf_l po W gen) m r H
  rw [eq] at rr
  obtain ⟨D',sq',table⟩ := move_table z Z W U p q d e over po gen i gi m agree rr real sq read
  exact ⟨q.map α,q.map A,q.map P,q.map R,D',q.mem.mpr ha,(as_standard W).mpr lq,sq',table⟩

#print axioms move_read
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
