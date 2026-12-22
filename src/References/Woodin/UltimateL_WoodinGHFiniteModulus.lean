import UltimateL_WoodinGHQuantifierDerivation

/-! Uniform continuity under any enumeration of finite words.
Finite bounds are found by induction in the model. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable {N L n m U V : M.Domain} (hw : M.IsOmega w)

set_predicate GhCoversSlots / ghCoversSlots_m (L n N m) in M :=
  ⟪∀ i ∈ n, ∀ t, rd_entry0_sat_l(i,t,L) → ∃ j ∈ m, rd_entry0_sat_l(j,t,N)⟫

set_predicate GhUniformRead / ghUniformRead_m (w T) in M :=
  ⟪∀ N, GhEnumeration(w,N) → ∀ n ∈ w, ∃ m ∈ w, ∀ F A G B,
    rd_entry0_sat_l(F,A,T) → rd_entry0_sat_l(G,B,T) →
    GhPrefixSlots(N,m,F,G) → GhPrefixSlots(N,n,A,B)⟫

include Z in
theorem gh_max_nat {a b : M.Domain} (ord : M.IsOrdinal w)
    (aw : M.mem a w) (bw : M.mem b w) :
    ∃ c, M.mem c w ∧ M.MemberSubset a c ∧ M.MemberSubset b c := by
  rcases KP.ordinal_trichotomy_l K (ord.mem aw) (ord.mem bw) with rfl|lt|gt
  · exact ⟨a,aw,fun _ h => h,fun _ h => h⟩
  · exact ⟨b,bw,(ord.mem bw).transitive.memberSubset lt,fun _ h => h⟩
  · exact ⟨a,aw,fun _ h => h,(ord.mem aw).transitive.memberSubset gt⟩

include Z hw in
theorem gh_reindex_slots (source : GhEnumeration (M := M) w N)
    (target : GhEnumeration (M := M) w L) :
    ∀ n, M.mem n w → ∃ m, M.mem m w ∧ GhCoversSlots (M := M) L n N m := by
  apply hw.induction (fun n => ∃ m, M.mem m w ∧ GhCoversSlots (M := M) L n N m)
  · obtainₛ B,b := ⟪n ∈ w | ∃ m ∈ w, GhCoversSlots(L,n,N,m)⟫
    exact ⟨B,b⟩
  · intro n empty
    obtain ⟨o,_,ow⟩ := hw.1.1
    exact ⟨o,ow,fun i hi => (empty i hi).elim⟩
  · rintro n nw ⟨m,mw,old⟩ l suc
    obtain ⟨t,nt⟩ := target.1 n nw
    obtain ⟨k,kw,_,tf⟩ := target.2.2.1 n t nt
    obtain ⟨j,jw,jt⟩ := source.2.2.2 k t kw tf
    obtain ⟨p,sp,pw⟩ := hw.1.2 j jw
    obtain ⟨d,dw,md,pd⟩ := gh_max_nat Z (hw.isOrdinal K) mw pw
    refine ⟨d,dw,?_⟩
    intro i il v iv
    rcases (suc i).mp il with hi|eq
    · obtain ⟨r,rm,rv⟩ := old i hi v iv
      exact ⟨r,md r rm,rv⟩
    · obtain rfl := Z.1.eq_of_same_members _ _ eq
      obtain rfl := target.2.1 _ _ _ nt iv
      exact ⟨j,pd j sp.predecessor_mem,jt⟩

theorem gh_local_uniform (loc : ∀ F A G B s, Rd_entry_d F A T → Rd_entry_d G B T →
    GhAgrees (M := M) s F G → GhAgrees (M := M) s A B) :
    GhUniformRead (M := M) w T := by
  intro N _ n nw
  exact ⟨n,nw,fun F A G B fa gb eq i hi t it => loc F A G B t fa gb (eq i hi t it)⟩

theorem gh_uniform_chain (left : GhUniformRead (M := M) w T)
    (right : GhUniformRead (M := M) w U)
    (read : ∀ F W, Rd_entry_d F W V ↔ GhViaTable (M := M) T U F W) :
    GhUniformRead (M := M) w V := by
  intro N sch n nw
  obtain ⟨j,jw,last⟩ := right N sch n nw
  obtain ⟨m,mw,first⟩ := left N sch j jw
  refine ⟨m,mw,?_⟩
  intro F A G B fa gb eq
  obtain ⟨C,fc,ca⟩ := (read F A).mp fa
  obtain ⟨D,gd,db⟩ := (read G B).mp gb
  exact last C A D B ca db (first F C G D fc gd eq)

include hw index in
theorem gh_finite_uniform (sch : GhEnumeration (M := M) w L)
    (fin : GhFiniteRead (M := M) w L T)
    (out : ∀ F A, Rd_entry_d F A T → ∃ B, Fn0_d I B A) :
    GhUniformRead (M := M) w T := by
  intro N enum n nw
  obtain ⟨m,mw,cover⟩ := gh_reindex_slots Z hw enum sch n nw
  refine ⟨m,mw,?_⟩
  intro F A G B fa gb eq i hi t it s μ st
  obtain ⟨_,af⟩ := out F A fa
  obtain ⟨_,bf⟩ := out G B gb
  obtain ⟨k,_,ki,tf⟩ := enum.2.2.1 i t it
  have same (si : M.mem s I) a b (sa : Rd_entry_d s a A) (sb : Rd_entry_d s b B) : a = b := by
    obtain ⟨j,_,sf⟩ := (index s).mp si
    have fn := fn0_of_function_l K sf
    refine fin F A G B j s a b fa gb fn ?_ sa sb
    intro r rj u ru
    obtain ⟨_,_,d,h,ds⟩ := fn.2.1 r rj
    have ri := ki r (tf.bound_l ⟨d,h,st d ds⟩).1
    obtain ⟨l,lm,lu⟩ := cover r (((hw.isOrdinal K).mem nw).transitive i hi r ri) u ru
    exact eq l lm u lu
  constructor
  · intro sa
    have si := (af.bound_l sa).1
    obtain ⟨b,_,sb⟩ := bf.2.1 s si
    exact (same si μ b sa sb).symm ▸ sb
  · intro sb
    have si := (bf.bound_l sb).1
    obtain ⟨a,_,sa⟩ := af.2.1 s si
    exact same si a μ sa sb ▸ sa

#print axioms gh_max_nat
#print axioms gh_reindex_slots
#print axioms gh_local_uniform
#print axioms gh_uniform_chain
#print axioms gh_finite_uniform
end UltimateL.Intro.RankMarker
