import UltimateL_WoodinGHSteelScaleFromReflection
import UltimateL_WoodinGHSliceReads
import UltimateL_WoodinGHOneSidedBoundary

/-! Actual continuous sections for literal real parameters and the
presented-witness locus of the four-variable real matrix. No fixed real
parameter is assumed OD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem gh_join_digit {w L c y i j a : M.Domain}
    (fn : M.IsSetFunctionFromTo J L w w) (r : Re_d J L c y) (ij : Rd_entry_d i j L) :
    Rd_entry_d j a c ↔ Rd_entry_d i a y := by
  refine ⟨fun ja => (r.2 i a).mpr ⟨j,ij,ja⟩,?_⟩
  intro ia
  obtain ⟨j',ij',ja⟩ := (r.2 i a).mp ia
  exact fn.1.2 i j' j ij' ij ▸ ja

set_option maxHeartbeats 2500000 in
/-- Fix the left half of an even/odd real code. Joining the varying
right half is a function of the model with an actual prefix modulus. -/
theorem gh_split_left_slice_map {w R a : M.Domain} (real : Baire_d J w R) (ar : M.mem a R) :
    ∃ F, Map (M:=M) w R F ∧ ∀ y c, Rd_entry_d y c F → GhSplit Z w c a y := by
  obtain ⟨L,H,k⟩ := gh_clock_exists Z real.1
  have fL := k.turns.left.1
  have fH := k.turns.right.1
  have clocks : GhDigits Z w L H := ⟨fL,fH,k.left_read,k.right_read⟩
  obtainₛ (point) F,fn,edges := ⟪y ∈ R ↦ c ∈ R | c ∈ R ∧ Re_d(L,c,a) ∧ Re_d(H,c,y)⟫ using J
  case total =>
    intro y yr
    obtain ⟨c,cf,rc,ry⟩ := k.turns.join ((real.2 a).mp ar) ((real.2 y).mp yr)
    exact ⟨c,(real.2 c).mpr cf,rc,ry⟩
  case unique =>
    rintro y _ c d ⟨cr,rc,ry⟩ ⟨dr,da,dy⟩
    have cf := (real.2 c).mp cr
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K cf) (fn0_of_function_l K ((real.2 d).mp dr))
    intro i iw
    obtain ⟨j,_,h⟩ := k.turns.cover i iw
    obtain ⟨b,_,ib⟩ := cf.2.2 i iw
    refine ⟨b,ib,?_⟩
    rcases h with h|h
    · exact (gh_join_digit Z fL da h).mpr ((gh_join_digit Z fL rc h).mp ib)
    · exact (gh_join_digit Z fH dy h).mpr ((gh_join_digit Z fH ry h).mp ib)
  refine ⟨F,⟨fn0_of_function_l K fn,?_⟩,fun y c yc =>
    ⟨L,H,clocks,((edges y c).mp yc).2.2⟩⟩
  intro y _ c _ yc i iw
  obtain ⟨j,jw,h⟩ := k.turns.cover i iw
  obtain ⟨n,ni,nw⟩ := real.1.1.2 j jw
  refine ⟨n,nw,?_⟩
  intro y' _ c' _ yc' near d id
  have oc := ((edges y c).mp yc).2.2
  have nc := ((edges y' c').mp yc').2.2
  rcases h with l|r
  · exact (gh_join_digit Z fL nc.1 l).mpr ((gh_join_digit Z fL oc.1 l).mp id)
  · exact (gh_join_digit Z fH nc.2 r).mpr (near j ni.predecessor_mem d
      ((gh_join_digit Z fH oc.2 r).mp id))

set_predicate GhSteelFourPack / ghSteelFourPack_m (w R c z x f g) in M using Z, Z.1 :=
  ⟪∃ d ∈ R, ∃ k ∈ R, GhSplit(w,k,g,f) ∧ GhSplit(w,d,k,x) ∧ GhSplit(w,c,d,z)⟫

set_option maxHeartbeats 2600000 in
theorem gh_steel_four_names {w R : M.Domain} (real : Baire_d J w R) :
    ∃ v : M.Domain → Fin 4 → M.Domain, GhVariables (M:=M) w v ∧
      ∀ c, M.mem c R → ∀ z x f g, GhSteelFourPack Z w R c z x f g ↔ v c = (fun i => [z,x,f,g].get i) := by
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  let v₁ (c : M.Domain) : Fin 1 → M.Domain := fun _ => c
  let v₂ (c : M.Domain) : Fin 2 → M.Domain := Fin.cases (r c) (v₁ (l c))
  let v₃ (c : M.Domain) : Fin 3 → M.Domain := Fin.cases (r c) (v₂ (l c))
  let v₄ (c : M.Domain) : Fin 4 → M.Domain := Fin.cases (r c) (v₃ (l c))
  have n₁ : GhVariables (M:=M) w v₁ := fun _ => gh_real_id Z real
  have n₂ : GhVariables (M:=M) w v₂ := gh_variables_push Z real co n₁
  have n₃ : GhVariables (M:=M) w v₃ := gh_variables_push Z real co n₂
  have n₄ : GhVariables (M:=M) w v₄ := gh_variables_push Z real co n₃
  refine ⟨v₄,n₄,?_⟩
  intro c cr z x f g
  have cf := fn0_of_function_l K ((real.2 c).mp cr)
  have df := co.1.2.2 c cf
  have kf := co.1.2.2 (l c) df
  refine ⟨?_,?_⟩
  · rintro ⟨d,dr,k,kr,pk,pd,pc⟩
    obtain ⟨hd,hz⟩ := gh_split_eq Z real.1 (split c cf) pc
    have cd := hd.symm ▸ pd
    obtain ⟨hk,hx⟩ := gh_split_eq Z real.1 (split (l c) df) cd
    have ck := hk.symm ▸ pk
    obtain ⟨hg,hf⟩ := gh_split_eq Z real.1 (split (l (l c)) kf) ck
    exact funext (Fin.cases hz (Fin.cases hx (Fin.cases hf (Fin.cases hg (fun i => i.elim0)))))
  · intro eq
    have hz : r c = z := congrFun eq (0 : Fin 4)
    have hx : r (l c) = x := congrFun eq (1 : Fin 4)
    have hf : r (l (l c)) = f := congrFun eq (2 : Fin 4)
    have hg : l (l (l c)) = g := congrFun eq (3 : Fin 4)
    refine ⟨l c,(real.2 _).mpr (fn0_function_l K df),l (l c),(real.2 _).mpr (fn0_function_l K kf),?_,?_,?_⟩
    · exact hg ▸ hf ▸ split (l (l c)) kf
    · exact hx ▸ split (l c) df
    · exact hz ▸ split c cf

theorem gh_steel_four_slice_map {w R x f g : M.Domain} (real : Baire_d J w R)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) :
    ∃ F, Map (M:=M) w R F ∧ ∀ z c, Rd_entry_d z c F → GhSteelFourPack Z w R c z x f g := by
  obtain ⟨k,kr,pk⟩ := gh_split_pair Z real gr fr
  obtain ⟨d,dr,pd⟩ := gh_split_pair Z real kr xr
  obtain ⟨F,map,read⟩ := gh_split_left_slice_map Z real dr
  exact ⟨F,map,fun z c zc => ⟨d,dr,k,kr,pk,pd,read z c zc⟩⟩

variable (φ : Rt_form_m 4)
attribute [local simp] ghRTFour_m_freeClosed

set_option maxHeartbeats 6000000 in
set_predicate GhSteelFourPoint / ghSteelFourPoint_m (w R θ c) in M using Z, Z.1, J, φ :=
  ⟪∃ z ∈ R, ∃ x ∈ R, ∃ f ∈ R, ∃ g ∈ R, GhSteelFourPack(w,R,c,z,x,f,g) ∧
    ∃ B, GhPresented(w,R,θ,B) ∧ ghRTFour_sat_l(B,R,z,x,f,g)⟫

set_option maxHeartbeats 8000000 in
/-- The actual global packed locus uses presented witnesses only.
Its definition does not presuppose any witness reflection for other
parameter tuples. -/
theorem gh_steel_presented_four_locus {w R θ : M.Domain} (real : Baire_d J w R) :
    ∃ U, ∃ v : M.Domain → Fin 4 → M.Domain, GhVariables (M:=M) w v ∧
      M.MemberSubset U R ∧
      (∀ c, M.mem c R → ∀ z x f g, GhSteelFourPack Z w R c z x f g ↔ v c = (fun i => [z,x,f,g].get i)) ∧
      ∀ c, M.mem c R → (M.mem c U ↔ ∃ B, GhPresented Z w R θ B ∧ Rt_truth_d B R φ (v c)) := by
  obtain ⟨v,names,codes⟩ := gh_steel_four_names Z real
  obtainₛ U,read := ⟪c ∈ R | GhSteelFourPoint[φ] (w,R,θ,c)⟫
  refine ⟨U,v,names,fun c cu => ((read c).mp cu).1,codes,fun c cr => ?_⟩
  refine ((read c).trans (and_iff_right cr)).trans ⟨?_,?_⟩
  · rintro ⟨z,_,x,_,f,_,g,_,pack,B,pres,truth⟩
    have eq := (codes c cr z x f g).mp pack
    exact ⟨B,pres,eq.symm ▸ truth⟩
  · rintro ⟨B,pres,truth⟩
    have cf := fn0_of_function_l K ((real.2 c).mp cr)
    have vr i := (real.2 (v c i)).mpr (fn0_function_l K ((names i).2.2 c cf))
    have eq : v c = (fun i => [v c 0,v c 1,v c 2,v c 3].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    exact ⟨v c 0,vr 0,v c 1,vr 1,v c 2,vr 2,v c 3,vr 3,
      (codes c cr (v c 0) (v c 1) (v c 2) (v c 3)).mpr eq,B,pres,eq ▸ truth⟩

set_option maxHeartbeats 9000000 in
/-- The exact real section with a truly SCS matrix witness is itself
ordinary Suslin, even with arbitrary real x, f, and g. Reflection
is not necessary to represent this section: the global packed locus
includes only points already having a presented witness, and a
branch anywhere in a local tree still gives a presented witness. -/
theorem gh_steel_fixed_scs_locus_suslin {w R θ A S x f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (minimum : ∀ I, Fseq_space_d J w w I → GhDegreeMinimum Z R I)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) :
    ∃ D α, M.mem α θ ∧ GhOrdinaryProjection Z w α D ∧
      ∀ z, M.mem z D ↔ M.mem z R ∧ ∃ B, GhTwoSuslin Z w R B ∧ GhRTFour φ B R z x f g := by
  obtain ⟨U,v,names,ur,packed,law⟩ := gh_steel_presented_four_locus Z φ real
  have cover := gh_steel_pointwise_od_trees_of_presented Z real ad dc th sub seed all minimum φ names ur
    (fun c cr B h t => (law c cr).mpr ⟨B,h,t⟩) (fun c cu => (law c (ur c cu)).mp cu)
  obtain ⟨β,Q,H,T,ob,pq,fs,tree,_,proj⟩ := tree_from_unbounded_pointwise_same_model_od_trees Z real.1 cover
  have projU : GhOrdinaryProjection Z w β U := ⟨Q,H,T,pq,fs,tree,fun c _ => (proj c).symm⟩
  obtain ⟨F,map,put⟩ := gh_steel_four_slice_map Z real xr fr gr
  obtainₛ D,read := ⟪z ∈ R | ∃ c ∈ U, rd_entry0_sat_l(z,c,F)⟫
  have dr : M.MemberSubset D R := fun z dz => ((read z).mp dz).1
  have pre {z c : M.Domain} (zr : M.mem z R) (zc : Rd_entry_d z c F) :
      M.mem z D ↔ M.mem c U := by
    refine ((read z).trans (and_iff_right zr)).trans ⟨?_,fun cu => ⟨c,cu,zc⟩⟩
    rintro ⟨d,du,zd⟩
    exact (fn0_function_l K map.1).1.2 z d c zd zc ▸ du
  have red : Reduces (M:=M) w R D U := ⟨F,map,fun _ zr _ _ zc => pre zr zc⟩
  obtain ⟨α,at',projD⟩ := gh_suslin_of_reduces Z real th dr red ob projU
  refine ⟨D,α,at',projD,?_⟩
  intro z
  refine ⟨?_,?_⟩
  · intro dz
    have zr := dr z dz
    obtain ⟨c,cr,zc⟩ := map.1.2.1 z zr
    obtain ⟨B,pres,truth⟩ := (law c cr).mp ((pre zr zc).mp dz)
    have eq := (packed c cr z x f g).mp (put z c zc)
    refine ⟨zr,B,gh_two_suslin_of_presented Z real ad dc th pres,?_⟩
    change Rt_truth_d B R φ (fun i => [z,x,f,g].get i)
    exact eq ▸ truth
  · rintro ⟨zr,B,two,truth⟩
    obtain ⟨c,cr,zc⟩ := map.1.2.1 z zr
    have eq := (packed c cr z x f g).mp (put z c zc)
    exact (pre zr zc).mpr ((law c cr).mpr ⟨B,(gh_martin_two_suslin Z real ad dc th two).1,eq.symm ▸ truth⟩)

set_option maxHeartbeats 9000000 in
/-- A fixed matrix's arbitrary-witness section agrees with the true
SCS-witness section once reflection has been proved for that section.
No reflection for unrelated parameters is needed. -/
theorem gh_steel_fixed_matrix_suslin_of_reflection {w R θ A S x f g D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (minimum : ∀ I, Fseq_space_d J w w I → GhDegreeMinimum Z R I)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) (dr : M.MemberSubset D R)
    (sound : ∀ z, M.mem z R → ∀ B, GhTwoSuslin Z w R B → GhRTFour φ B R z x f g → M.mem z D)
    (reflect : ∀ z, M.mem z D → ∃ B, GhTwoSuslin Z w R B ∧ GhRTFour φ B R z x f g) :
    ∃ α, M.mem α θ ∧ GhOrdinaryProjection Z w α D := by
  obtain ⟨C,α,at',t,e⟩ := gh_steel_fixed_scs_locus_suslin Z φ real ad dc th sub seed all minimum xr fr gr
  have eq : C = D := by
    apply Z.1.eq_of_same_members
    intro z
    refine (e z).trans ⟨?_,fun zd => ⟨dr z zd,reflect z zd⟩⟩
    rintro ⟨zr,B,two,t⟩
    exact sound z zr B two t
  exact ⟨α,at',eq ▸ t⟩

#print axioms gh_split_left_slice_map
#print axioms gh_steel_four_names
#print axioms gh_steel_four_slice_map
#print axioms gh_steel_presented_four_locus
#print axioms gh_steel_fixed_scs_locus_suslin
#print axioms gh_steel_fixed_matrix_suslin_of_reflection
end UltimateL.Intro.RankMarker
