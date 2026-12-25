import UltimateL_WoodinIssue30TraceOfFive
/-!
# The full image of finite conditions

The models need not have external standard ω. Pull an enumeration of
the finite graph back with the same internal length and then take its
range; no induction along an external enumeration of a condition.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
  (j : FullMap M N) {w δ A B P R : M.Domain} (hw : M.IsOmega w)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l

include Z W hw in
theorem pull_finite {x : N.Domain} (fin : Finite_d J (j.map w) x)
    (sub : N.MemberSubset x (j.map A)) : ∃ a, j.map a = x := by
  have nw := image_omega_kp_l j.map j.inj j.full Z l hw
  obtain ⟨n,hn,size⟩ := fin
  obtain ⟨m,f,hm,_,bf⟩ := ZF.small_enumeration_l J W (ZF.omega_cardinal_l J W nw) hn size
  have fn : N.IsSetFunctionFromTo J f m (j.map A) := by
    refine ⟨bf.1.1.1,bf.1.1.2.1,?_⟩
    intro i hi
    obtain ⟨z,hz,iz⟩ := bf.1.1.2.2 i hi
    exact ⟨z,sub z hz,iz⟩
  obtain ⟨r,g,_,_,rfl,rfl⟩ := image_finite_function_pull_l Z W j.map j.inj j.full hw nw hm fn
  obtainₛ a,ran := ⟪z ∈ A | ∃ i ∈ r, entry_sat_l(i,z,g)⟫
  refine ⟨a,W.1.eq_of_same_members _ _ ?_⟩
  intro z
  apply (j.full a z).trans
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨_,i,_,ib⟩ := (ran b).mp hb
    exact bf.1.1.output_mem_of_pairMember
      ((image_entry_iff_l j.map j.inj j.full (KP.exists_pair k) W.1 i b g).mp ib)
  · intro hz
    obtain ⟨b,hb,rfl⟩ := (j.full A z).mp (sub _ hz)
    obtain ⟨i,hi,ib⟩ := bf.2 _ hz
    obtain ⟨c,hc,rfl⟩ := (j.full r i).mp hi
    exact ⟨b,(ran b).mpr ⟨hb,c,hc,
      (image_entry_iff_l j.map j.inj j.full (KP.exists_pair k) W.1 c b g).mpr ib⟩,rfl⟩

include Z W hw in
theorem pull_fn {x : N.Domain} (f : Fn_d J (j.map w) (j.map A) (j.map B) x) :
    ∃ a, j.map a = x := by
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I A B
  apply pull_finite Z W j hw f.2 (A:=X)
  have prod' := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair l) j.map j.inj j.full prod
  intro p hp
  obtain ⟨a,b,pair⟩ := f.1.1.1 p hp
  obtain ⟨ha,hb⟩ := f.1.2 a b ⟨p,pair,hp⟩
  exact (prod' p).mpr ⟨a,ha,b,hb,pair⟩

include Z W hw in
theorem fn_image {a : M.Domain} :
    Fn_d I w A B a ↔ Fn_d J (j.map w) (j.map A) (j.map B) (j.map a) := by
  have nw := image_omega_kp_l j.map j.inj j.full Z l hw
  apply and_congr _ (image_finite_set_iff_l Z W j.map j.inj j.full hw nw)
  refine ⟨image_pfn_l j.map j.inj j.full,?_⟩
  intro h
  have edge := link_entry k W.1 j
  refine ⟨⟨?_,fun x y z xy xz => j.inj (h.1.2 _ _ _ ((edge x y a).mp xy)
    ((edge x z a).mp xz))⟩,?_⟩
  · intro p hp
    obtain ⟨_,_,pair⟩ := h.1.1 _ (j.mem.mpr hp)
    obtain ⟨x,y,q,_,_⟩ := image_kpair_pull_l k W.1 j.map j.inj j.full pair
    exact ⟨x,y,q⟩
  · intro x y xy
    obtain ⟨hx,hy⟩ := h.2 _ _ ((edge x y a).mp xy)
    exact ⟨j.mem.mp hx,j.mem.mp hy⟩

include Z W in
theorem values_image {a : M.Domain} :
    LevyValues (M:=M) w δ a ↔ LevyValues (M:=N) (j.map w) (j.map δ) (j.map a) := by
  constructor
  · intro h x y xy
    obtain ⟨b,c,bc,rfl,rfl⟩ := image_entry_pull_l k W.1 j.map j.inj j.full xy
    obtain ⟨α,ha,n,hn,pair,m⟩ := h b c bc
    exact ⟨j.map α,j.mem.mpr ha,j.map n,j.mem.mpr hn,image_kpair_l j.map j.full pair,
      j.mem.mpr m⟩
  · intro h b c bc
    obtain ⟨α,ha,n,hn,pair,m⟩ := h _ _ ((link_entry k W.1 j b c a).mp bc)
    obtain ⟨t,ht,rfl⟩ := (j.full δ α).mp ha
    obtain ⟨r,hr,rfl⟩ := (j.full w n).mp hn
    exact ⟨t,ht,r,hr,(image_kpair_iff_l k W.1 j.map j.inj j.full).mpr pair,j.mem.mp m⟩

include Z W in
theorem order_image (o : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ M.MemberSubset b a) :
    ∀ a b, Entry_d N a b (j.map R) ↔ N.mem a (j.map P) ∧ N.mem b (j.map P) ∧ N.MemberSubset b a := by
  intro a b
  constructor
  · intro h
    obtain ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l k W.1 j.map j.inj j.full h
    obtain ⟨hx,hy,sub⟩ := (o x y).mp xy
    exact ⟨j.mem.mpr hx,j.mem.mpr hy,(image_subset_iff_l j.map j.inj j.full).mpr sub⟩
  · rintro ⟨ha,hb,sub⟩
    obtain ⟨x,hx,rfl⟩ := (j.full P a).mp ha
    obtain ⟨y,hy,rfl⟩ := (j.full P b).mp hb
    exact (link_entry k W.1 j x y R).mp ((o x y).mpr ⟨hx,hy,
      (image_subset_iff_l j.map j.inj j.full).mp sub⟩)

include hw in
theorem levy_image (L : Levy Z w δ A P R) :
    Levy W (j.map w) (j.map δ) (j.map A) (j.map P) (j.map R) := by
  refine ⟨image_product_l j.map j.inj j.full L.positions,?_,order_image Z W j L.order⟩
  intro x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := (j.full P x).mp h
    obtain ⟨fn,val⟩ := (L.conditions a).mp ha
    exact ⟨(fn_image Z W j hw).mp fn,(values_image Z W j).mp val⟩
  · rintro ⟨fn,val⟩
    obtain ⟨a,rfl⟩ := pull_fn Z W j hw fn
    exact j.mem.mpr ((L.conditions a).mpr ⟨(fn_image Z W j hw).mpr fn,
      (values_image Z W j).mpr val⟩)

#print axioms pull_finite
#print axioms pull_fn
#print axioms levy_image
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
