import UltimateL_WoodinGHTraceReal
import UltimateL_WoodinGHFixedTest

/-! Read the original decoder inside ZF + DC and isolate the one
marked column carrying the actual seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

open UltimateL.Sealing.Reduction

/-- The free ordinal is evaluated by the original formula, with no
existential quantifier over replacement formulas. -/
def GhOriginalOn (Y x : M.Domain) : Prop :=
  M.mem x Y ∧ ∃ q, M.IsOrdinal q ∧ M.mem q Y ∧
    ∀ y, M.mem y Y → ∀ z,
      (Formula.satisfies (((⟨fun i => [q,z].get i,fun _ => q⟩ : Env M 2).push y).push Y)
        (lr_rel_m decode .newest (fun i => .bound i.succ.castSucc)) ↔ y = x)

theorem GhOriginalOn.defined {Y x : M.Domain} (h : GhOriginalOn (M := M) Y x) :
    DefinedOn (M := M) Y x := by
  obtain ⟨hx,q,oq,hq,law⟩ := h
  exact ⟨hx,q,oq,hq,decode,decode_closed,law⟩

set_option maxHeartbeats 650000 in
include Z in
private theorem gh_original_native (φ : Formula 1 2) (cl : φ.FreeClosed) {Y x : M.Domain} (tr : M.TransitiveSet Y) (hx : M.mem x Y)
    (raw : let L := rt_model_l Y ⟨⟨x,hx⟩⟩
           let a : L.Domain := ⟨x,hx⟩
           Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env L 1) (gh_raw_od_m φ)) :
    (M.mem x Y ∧ ∃ q, M.IsOrdinal q ∧ M.mem q Y ∧
    ∀ y, M.mem y Y → ∀ z,
      (Formula.satisfies (((⟨fun i => [q,z].get i,fun _ => q⟩ : Env M 2).push y).push Y)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc)) ↔ y = x)) := by
  let ny : Nonempty {v // M.mem v Y} := ⟨⟨x,hx⟩⟩
  let L := rt_model_l Y ny
  let a : L.Domain := ⟨x,hx⟩
  obtain ⟨q,oq,law⟩ := (gh_raw_od_model_truth L a φ cl).mp raw
  let ρ : Env L 1 := ⟨fun _ => q,fun _ => q⟩
  have ord := (rt_model_delta_l tr ny (KP.ord0_delta_l .newest) ρ).trans
    (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val ρ) .newest)
  refine ⟨hx,q.val,ord.mp oq,q.property,?_⟩
  intro y hy z
  let b : L.Domain := ⟨y,hy⟩
  have same : L.SameMembers b a ↔ y = x :=
    ⟨fun h => congrArg Subtype.val ((rt_model_ext_l Z.1 tr ny).eq_of_same_members b a h),
      fun h => by rw [show b = a from Subtype.ext h]; exact fun _ => Iff.rfl⟩
  exact (sc_relative_sat_l tr ny φ cl
    (⟨Fin.cases b (fun _ => q),fun _ => q⟩ : Env L 2)
    (((⟨fun i => [q.val,z].get i,fun _ => q.val⟩ : Env M 2).push y).push Y)
    .newest (fun i => .bound i.succ.castSucc) rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))).trans ((law b).trans same)

variable {w R f g x E A b P Y S : M.Domain} (real : Baire_d J w R)
    (dc : Dc_d J w) (idx : Kc_index_d J w f g)

include real dc idx in
theorem gh_no_real_chain_dc (test : GhNoRealChain (M := M) w f g R P) :
    Wf_rel_d R P := by
  apply wf_of_no_desc_l Z dc
  intro F fn bad
  obtain ⟨c,cr,read⟩ := gh_encode_packed_chart Z real idx (fn0_function_l (ZF.modelsKP Z) fn)
  apply test c cr
  intro i j a b iw jw _ _ succ ia jb
  exact bad _ _ _ _ succ ((read i a).mpr ⟨iw,ia⟩) ((read j b).mpr ⟨jw,jb⟩)

/-- The continuous input map selects precisely one marked column. -/
def GhColumnMap (w R f g b h : M.Domain) : Prop :=
  Map (M := M) w R h ∧ ∀ y, M.mem y R → ∀ c, Rd_entry_d y c h →
    ∃ a, GhCodePair w f g y f a ∧ GhCodePair w f g a b c

include real idx in
theorem gh_column_map_exists (br : M.mem b R) :
    ∃ h, GhColumnMap (M := M) w R f g b h := by
  obtain ⟨u,m,first⟩ := gh_pair_map Z real idx
    ((real.2 f).mpr (fn0_function_l (ZF.modelsKP Z) idx.fst))
  obtain ⟨v,n,last⟩ := gh_pair_map Z real idx br
  obtain ⟨h,hc⟩ := cp0_exists_l (ZF.modelsKP Z) m.1 n.1
  have split {y c} (yr : M.mem y R) (yc : Rd_entry_d y c h) :
      ∃ a, M.mem a R ∧ Rd_entry_d y a u ∧ Rd_entry_d a c v := by
    obtain ⟨a,ar,d,dr,ya,ac,yd⟩ := hc.2 y yr
    obtain rfl := hc.1.2.2 y yr d dr c (hc.1.bound_l yc).2 yd yc
    exact ⟨a,ar,ya,ac⟩
  refine ⟨h,⟨hc.1,?_⟩,?_⟩
  · intro y yr c cr yc i iw
    obtain ⟨a,ar,ya,ac⟩ := split yr yc
    obtain ⟨j,jw,d₂⟩ := n.2 a ar c cr ac i iw
    obtain ⟨k,kw,d₁⟩ := prefix_modulus Z real m yr ar ya j jw
    refine ⟨k,kw,fun z zr t tr zt near => ?_⟩
    obtain ⟨l,lr,zl,lt⟩ := split zr zt
    exact d₂ l lr t tr lt (d₁ z zr l lr zl near)
  intro y yr c yc
  obtain ⟨a,_,ya,ac⟩ := split yr yc
  exact ⟨a,first y a ya,last a c ac⟩

/-- The recovered seed and the fixed definition lie on the same Jensen level. -/
def GhOriginalSeed (R x A S Y : M.Domain) : Prop :=
  M.MemberSubset A R ∧ Seed (M := M) A R S ∧ M.TransitiveSet Y ∧
    (∃ sy : M.mem S Y, GhReadyAt (M := M) S Y sy) ∧
    (∃ β, M.IsLimitOrdinal β ∧ Ja_d (M := M) S β Y ∧
      (∀ a, M.mem a β ↔ M.mem a Y ∧ M.IsOrdinal a) ∧ LimitCrossValues_d β Y) ∧
    GhOriginalOn (M := M) Y x

def GhReadsColumns (w R f g E Y : M.Domain) : Prop :=
  ∀ B, M.mem B Y → ∃ b, M.mem b R ∧ ∀ y, M.mem y R → ∀ u c,
    GhCodePair w f g y f u → GhCodePair w f g u b c → (M.mem y B ↔ M.mem c E)

include real dc idx in
set_option maxHeartbeats 1700000 in
theorem gh_original_columns (er : M.MemberSubset E R) (xr : M.mem x R)
    (yes : Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i => [x,f,g].get i)) :
    ∃ A S Y, GhOriginalSeed (M := M) R x A S Y ∧ GhReadsColumns (M := M) w R f g E Y := by
  obtain ⟨P,⟨_,read,no,cg,rows,_,a,row,seedTest,odTest⟩,mark⟩ :=
    (gh_trace_real_truth_dc Z real dc idx er xr decode decode_closed).mp yes
  obtain ⟨Y,F,wf⟩ := wc_map_exists_l Z (gh_no_real_chain_dc Z real dc idx no)
  have all : M.MemberSubset R Y := by
    intro y yr
    obtain ⟨u,_,hit⟩ := rows y yr
    exact (wf.function.bound_l (gh_real_row_value Z wf cg hit)).2
  let p := ghCountedQuery Z real idx read
  obtain ⟨A,S,sub,seed,sy,ready⟩ := (gh_collapse_seed_iff Z p wf cg a all).mp seedTest
  have ax := gh_real_row_value Z wf cg row
  have orig := gh_original_native Z decode decode_closed wf.transitive (wf.function.bound_l ax).2
    ((gh_carrier_read Z p wf cg a ax (gh_raw_od_m decode)).mp odTest)
  refine ⟨A,S,Y,⟨sub,seed,wf.transitive,⟨sy,ready⟩,
    gh_ready_limit Z wf.transitive sy ready,orig⟩,?_⟩
  intro B by'
  obtain ⟨b,br,bb⟩ := wf.onto B by'
  refine ⟨b,br,?_⟩
  intro y yr u c yu uc
  have choice := gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc
  have edge : ∀ i j s t, Rd_entry_d i s F → Rd_entry_d j t F → (Rd_entry_d i j P ↔ M.mem s t) :=
    fun _ _ _ _ => wf.member_l Z cg
  rw [← gh_marked_reads_real Z real choice all wf edge mark yr yu bb, read]
  constructor
  · rintro ⟨_,_,d,ud,de⟩
    have eq := gh_pair_unique Z idx yu.1 (fn0_of_function_l (ZF.modelsKP Z) ((real.2 b).mp br)) ud uc
    exact eq ▸ de
  exact fun ce => ⟨(real.2 u).mpr (fn0_function_l (ZF.modelsKP Z) yu.1),br,c,uc,ce⟩

theorem GhOriginalSeed.members (orig : GhOriginalSeed (M := M) R x A S Y) :
    M.mem A Y ∧ M.mem R S ∧ M.mem R Y := by
  obtain ⟨_,⟨t,pa,tc⟩,tr,⟨sy,_⟩,_⟩ := orig
  have rs := tc.1 t tc.2.1 R ((pa R).mpr (.inr rfl))
  exact ⟨tr t (tr S sy t tc.2.1) A ((pa A).mpr (.inl rfl)),rs,tr S sy R rs⟩

include real dc idx in
set_option maxHeartbeats 1700000 in
theorem gh_original_column (er : M.MemberSubset E R) (xr : M.mem x R)
    (yes : Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i => [x,f,g].get i)) :
    ∃ A S Y b h, GhOriginalSeed (M := M) R x A S Y ∧ M.mem b R ∧
      GhColumnMap (M := M) w R f g b h ∧
      ∀ y, M.mem y R → ∀ c, Rd_entry_d y c h → (M.mem y A ↔ M.mem c E) := by
  obtain ⟨A,S,Y,orig,cols⟩ := gh_original_columns Z real dc idx er xr yes
  obtain ⟨b,br,law⟩ := cols A orig.members.1
  obtain ⟨h,hm⟩ := gh_column_map_exists Z real idx br
  refine ⟨A,S,Y,b,h,orig,br,hm,?_⟩
  intro y yr c yc
  obtain ⟨u,yu,uc⟩ := hm.2 y yr c yc
  exact law y yr u c yu uc

#print axioms gh_original_columns
#print axioms gh_no_real_chain_dc
#print axioms gh_column_map_exists
#print axioms gh_original_column
end UltimateL.Intro.RankMarker
