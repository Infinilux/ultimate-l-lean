import ColumnCapsuleExtend
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Literal membership diagram using an actual injective enumeration,
with no choice of new old labels. -/
theorem vp_injection_diagram {w T f : M.Domain} (tr : M.TransitiveSet T)
    (number : M.IsSetInjectionFromTo I f T w) :
    ∃D R g,M.MemberSubset D w∧Wc_iso_d D R T g∧
      (∀a i,Rd_entry_d a i f↔Rd_entry_d i a g)∧
      ∀i j,Rd_entry_d i j R↔∃a b,Rd_entry_d a i f∧Rd_entry_d b j f∧M.mem a b := by
  obtain ⟨D,range⟩ := ZF.exists_range_of_setFunction Z I number.1.1 number.1.2.1
  have fD : M.IsSetBijectionFromTo I f T D := by
    refine ⟨⟨⟨number.1.1,number.1.2.1,?_⟩,number.2⟩,?_⟩
    · intro x hx
      obtain ⟨n,_,xn⟩ := number.1.2.2 x hx
      exact ⟨n,(range n).mpr ⟨x,xn⟩,xn⟩
    · intro n hn
      obtain ⟨y,yn⟩ := (range n).mp hn
      exact ⟨y,number.1.input_mem_of_pairMember yn,yn⟩
  have dw n (hn : M.mem n D) : M.mem n w := by
    obtain ⟨y,yn⟩ := (range n).mp hn
    exact number.1.output_mem_of_pairMember yn
  obtain ⟨g,inv,reads⟩ := ZF.exists_inverseBijectionWithPairs Z I fD
  let ρ : Env M 1 := ⟨fun _=>g,fun _=>g⟩
  let φ : BinarySchema 1 := {code := closedₛ set[3] ⟪∃ a b,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 3)⌝ₛ,a,⌜(.bound 2 : Term 3)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 3)⌝ₛ,b,⌜(.bound 2 : Term 3)⌝ₛ) ∧ a ∈ b⟫ }
  have sat i j : φ.denote ρ i j↔∃a b,Rd_entry_d i a g∧Rd_entry_d j b g∧M.mem a b := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨R,rel,edge⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ D
  have read i j : Rd_entry_d i j R↔∃a b,Rd_entry_d i a g∧Rd_entry_d j b g∧M.mem a b := by
    refine (edge i j).trans ⟨fun h=>(sat i j).mp h.2.2,?_⟩
    rintro ⟨a,b,ia,jb,ab⟩
    exact ⟨inv.1.1.input_mem_of_pairMember ia,inv.1.1.input_mem_of_pairMember jb,(sat i j).mpr ⟨a,b,ia,jb,ab⟩⟩
  have member i j a b (ia : Rd_entry_d i a g) (jb : Rd_entry_d j b g) :
      Rd_entry_d i j R↔M.mem a b := by
    refine (read i j).trans ⟨?_,fun h=>⟨a,b,ia,jb,h⟩⟩
    rintro ⟨u,v,iu,jv,uv⟩
    exact (inv.1.1.1.2 _ _ _ iu ia) ▸ (inv.1.1.1.2 _ _ _ jv jb) ▸ uv
  exact ⟨D,R,g,dw,⟨tr,fn0_of_function_l K inv.1.1,inv.2,
    fun a _ b _ x _ ax bx=>inv.1.2 a b x ax bx,fun a _ b _ x _ y _ ax by'=>member a b x y ax by'⟩,
    fun a i=>(reads i a).symm,fun i j=>(read i j).trans
      (exists_congr fun a=>exists_congr fun b=>and_congr (reads i a) (and_congr (reads j b) Iff.rfl))⟩

set_predicate VpRankTotal / vpRankTotal_m (D B g H o i a) in M using Z.1 :=
  ⟪(i∈D∧∃b∈B,rd_entry0_sat_l(i,b,g)∧rd_entry0_sat_l(b,a,H))∨
    (¬i∈D∧Formula.satisfies_extensionalEq_iff_eq(a,o))⟫

include Z in
/-- True ordinal rank values on every numerical label, with arbitrary
zero on the unused labels, so the actual rank query is total. -/
theorem vp_numbered_rank {w B D R g : M.Domain} (hw : M.IsOmega w)
    (_dw : M.MemberSubset D w) (h : Wc_iso_d D R B g)
    (bound : ∀i j,Rd_entry_d i j R→M.mem i D∧M.mem j D) :
    ∃κ ρ,M.IsOrdinal κ∧Fn0_d w κ ρ∧∀i j a b,M.mem i w→M.mem j w→
      Rd_entry_d i j R→Rd_entry_d i a ρ→Rd_entry_d j b ρ→M.mem a b := by
  obtain ⟨α,H,oa,hf,onto,read⟩ := ZF.rk_image_l I Z h.transitive
  obtain ⟨κ,ok,suc⟩ := KP.ordinal_successor_l K oa
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have ok0 : M.mem o κ := by
    obtain ⟨z,zκ,min⟩ := KP.mem_minimal_exists_d K ⟨α,suc.predecessor_mem⟩
    have eq : z=o := Z.1.eq_of_same_members z o (fun x=>iff_of_false
      (fun xz=>min x (ok.transitive z zκ x xz) xz) (oe x))
    exact eq ▸ zκ
  let φ : BinarySchema 5 := ⟨closedₛ vpRankTotal_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let σ : Env M 5 := ⟨fun i=>[D,B,g,H,o].get i,fun _=>o⟩
  have sat i a : φ.denote σ i a↔
      (M.mem i D∧∃b,M.mem b B∧Rd_entry_d i b g∧Rd_entry_d b a H)∨(¬M.mem i D∧a=o) := by
    simp only [φ,σ,schema_eval,vpRankTotal_sat_l Z]
    rfl
  obtain ⟨ρ,rf,rr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ σ (source:=w) (target:=κ)
    (fun i iw=>by
      by_cases id : M.mem i D
      · obtain ⟨b,bB,ib⟩ := h.function.2.1 i id
        obtain ⟨a,ba⟩ := (hf.2.1 b).mp bB
        exact ⟨a,(sat i a).mpr (.inl ⟨id,b,bB,ib,ba⟩)⟩
      · exact ⟨o,(sat i o).mpr (.inr ⟨id,rfl⟩)⟩)
    (fun i iw a b ia ib=>by
      rcases (sat i a).mp ia with ⟨id,x,xB,ix,xa⟩|⟨id,ha⟩ <;> rcases (sat i b).mp ib with ⟨jd,y,yB,iy,yb⟩|⟨jd,hb⟩
      · have eq := (fn0_function_l K h.function).1.2 i x y ix iy
        exact hf.1.2 x a b xa (eq.symm ▸ yb)
      · exact (jd id).elim
      · exact (id jd).elim
      · exact ha.trans hb.symm)
    (fun i a iw ia=>((sat i a).mp ia).elim
      (fun ⟨_,b,_,_,ba⟩=>(suc a).mpr (.inl (hf.output_mem_of_pairMember ba))) (fun ⟨_,eq⟩=>eq.symm ▸ ok0))
  refine ⟨κ,ρ,ok,fn0_of_function_l K rf,?_⟩
  intro i j a b iw jw ij ia jb
  obtain ⟨id,jd⟩ := bound i j ij
  rcases (sat i a).mp ((rr i a).mp ia).2 with ⟨_,x,xB,ix,xa⟩|⟨no,_⟩
  · rcases (sat j b).mp ((rr j b).mp jb).2 with ⟨_,y,yB,jy,yb⟩|⟨no,_⟩
    · exact ZF.rk_member_l I Z ((read x a).mp xa).2 ((read y b).mp yb).2
        ((h.member i id j jd x xB y yB ix jy).mp ij)
    · exact (no jd).elim
  · exact (no id).elim

#print axioms vp_injection_diagram
#print axioms vp_numbered_rank
end UltimateL.RouteCol

