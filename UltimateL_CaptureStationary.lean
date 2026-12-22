import UltimateL_CaptureProducts
import UltimateL_PrelimCollapse

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open YesMetaZFC.SetTheory.LargeCardinal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {δ b θ E F V S : M.Domain} {j : M.Domain → N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ZN" => ZFC.models_zf_l CN
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

variable {s W' π σ : N.Domain} {c : M.Domain → N.Domain}

namespace CutCopy

variable (d : CutCopy M N T j s W' π σ c)
include d


variable (Z' : M.Models ZF) (ZN' : N.Models ZF)
local notation "I₁" => kp_pair_l (ZF.modelsKP Z')
local notation "J₁" => kp_pair_l (ZF.modelsKP ZN')
variable (top : V_d (kp_pair_l (ZF.modelsKP Z')) θ T) (lim : M.IsLimitOrdinal θ)
    (hw : M.IsOmega ω) (wt : M.mem ω T) (bt : M.mem B T)
include top lim hw wt bt

theorem sequences (seq : Fseq_space_d I₁ ω B S) : Fseq_space_d J₁ (c ω) (c B) (c S) := by
  have st := ZF.v_fseq_mem_l I₁ Z' top lim hw wt bt seq
  intro f
  constructor
  · intro fs
    obtain ⟨u,us,rfl⟩ := (d.at_mem st _).mp fs
    obtain ⟨i,iw,fu⟩ := (seq _).mp us
    exact ⟨c i,(d.mem (d.source _ wt _ iw) wt).mpr iw,
      (d.function Z' ZN' (d.source _ wt _ iw) bt (d.source _ st _ us)).mpr fu⟩
  · rintro ⟨n,nw,fn⟩
    obtain ⟨i,iw,rfl⟩ := (d.at_mem wt _).mp nw
    have it := d.source _ wt _ iw
    obtain ⟨u,ut,rfl⟩ := d.function_copy Z' ZN' top lim it bt fn
    exact (d.mem ut st).mpr ((seq _).mpr ⟨i,iw,(d.function Z' ZN' it bt ut).mp fn⟩)

variable {a : M.Domain} (ha : M.mem a T)
include ha

/-- Target club functions are arbitrary; copy the graph back through the
Mostowski isomorphism, then transfer the source witness in the other direction. -/
theorem stationary (stat : Fs_stationary_d I₁ ω B S a) :
    Fs_stationary_d J₁ (c ω) (c B) (c S) (c a) := by
  obtain ⟨t,ta⟩ := stat.2.2.1
  have st := ZF.v_fseq_mem_l I₁ Z' top lim hw wt bt stat.1
  refine ⟨d.sequences Z' ZN' top lim hw wt bt stat.1,?_,
    ⟨c t,(d.mem (d.source _ ha _ ta) ha).mpr ta⟩,?_⟩
  · intro z za
    obtain ⟨x,xa,rfl⟩ := (d.at_mem ha _).mp za
    exact (d.sub (d.source _ ha _ xa) bt).mpr (stat.2.1 _ xa)
  intro F ff
  obtain ⟨f,ft,rfl⟩ := d.function_copy Z' ZN' top lim st bt ff
  obtain ⟨z,za,closed⟩ := stat.2.2.2 f ((d.function Z' ZN' st bt ft).mp ff)
  have zt := d.source _ ha _ za
  refine ⟨c z,(d.mem zt ha).mpr za,?_⟩
  intro n u y nw fs e
  obtain ⟨i,iw,rfl⟩ := (d.at_mem wt _).mp nw
  have it := d.source _ wt _ iw
  obtain ⟨v,vt,rfl⟩ := d.function_copy Z' ZN' top lim it zt fs
  obtain ⟨b,bB,rfl⟩ := (d.at_mem bt _).mp (ff.output_mem_of_pairMember e)
  have bT := d.source _ bt _ bB
  exact (d.mem bT zt).mpr (closed _ _ _ iw
    ((d.function Z' ZN' it zt vt).mp fs) ((d.edge vt bT ft).mp e))

theorem old_condition {δ' V' P : N.Domain} {k : Kind}
    (hw' : N.IsOmega (c ω)) (rank : V_d J₁ δ' V') (lim' : N.IsLimitOrdinal δ')
    (bv : N.mem (c B) V') (carrier : Carrier J₁ k (c ω) V' P)
    (stat : Fs_stationary_d I₁ ω B S a) (size : ∀ m, M.mem m a → Small I₁ k ω δ m) :
    N.mem (c a) P ∧ Support N (c a) (c B) := by
  have sa := d.stationary Z' ZN' top lim hw wt bt ha stat
  obtain ⟨PB,pow⟩ := ZF.exists_powerSet ZN' (c B)
  have av := v_subset_mem_l J₁ rank (v_power_mem_l J₁ rank lim' bv pow)
    (show N.MemberSubset (c a) PB from fun t ht => (pow t).mpr (sa.2.1 t ht))
  have un := Fs_stationary_d.union_l J₁ ZN' hw' sa
  have full : Ft_cond_d J₁ (c ω) V' (c a) := ⟨av,c B,c S,un,sa⟩
  refine ⟨?_,un⟩
  cases k with
  | full => exact (carrier _).mpr full
  | countable =>
    refine (carrier _).mpr ⟨full,?_⟩
    intro m hm
    obtain ⟨x,xa,rfl⟩ := (d.at_mem ha _).mp hm
    exact (d.compare Z' ZN' top lim (d.source _ ha _ xa) wt).mpr (size x xa)

end CutCopy
end UltimateL.CaptureModel
