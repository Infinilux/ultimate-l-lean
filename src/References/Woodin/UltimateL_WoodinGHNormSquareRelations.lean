import UltimateL_WoodinGHSaturatedNormSubset
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! A presented ordinal norm reads every internal binary relation on its
ordinal values, on pairs of its original real names. First form the actual
ordinal square and its lexicographic norm; Moschovakis coding then supplies
the required saturated subset. No choice of low-complexity pairing is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ η F S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
set_predicate GhLexSlot / ghLexSlot_m (η i j k) in M using J :=
  ⟪∃ b, ordMul(b,η,j) ∧ ordAdd(k,b,i)⟫

set_predicate GhNormPairSlot / ghNormPairSlot_m (w R η F t k) in M using Z,J :=
  ⟪∃ x ∈ R, ∃ y ∈ R, GhSplit(w,t,x,y) ∧ ∃ i ∈ η, ∃ j ∈ η,
    rd_entry0_sat_l(x,i,F) ∧ rd_entry0_sat_l(y,j,F) ∧ GhLexSlot(η,i,j,k)⟫

include Z in
private theorem slot_unique {i j k h : M.Domain} (oi : M.IsOrdinal i) (oj : M.IsOrdinal j)
    (u : GhLexSlot Z η i j k) (v : GhLexSlot Z η i j h) : k=h := by
  obtain ⟨b,bj,bi⟩ := u
  obtain ⟨c,cj,ci⟩ := v
  obtain ⟨_,_,un⟩ := ZF.ordinalMultiplication_existsUnique Z J η oj
  obtain rfl := (un _ bj).trans (un _ cj).symm
  obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique Z J b oi
  exact (un _ bi).trans (un _ ci).symm

include real ad dc th in
set_option maxHeartbeats 2200000 in
theorem gh_lex_square_norm {δ : M.Domain} (ord : M.IsOrdinal η)
    (nonempty : ∃ i, M.mem i η) (product : M.IsOrdinalMultiplication J δ η η)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F)) :
    ∃ G, M.IsSetFunctionFromTo J G R δ ∧ M.IsSetSurjectiveOnto J G R δ ∧
      GhBinaryTest Z w R θ (GhRankLt (M:=M) δ G) ∧
      ∀ t k, Rd_entry_d t k G ↔ M.mem t R ∧ GhNormPairSlot Z w R η F t k := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have ff {u} (h : M.mem u R) := fn0_of_function_l K ((real.2 u).mp h)
  have total i j (ih : M.mem i η) (jh : M.mem j η) :
      ∃ k, M.mem k δ ∧ GhLexSlot Z η i j k := by
    obtain ⟨b,bj,_⟩ := ZF.ordinalMultiplication_existsUnique Z J η (ord.mem jh)
    obtain ⟨k,ki,_⟩ := ZF.ordinalAddition_existsUnique Z J b (ord.mem ih)
    exact ⟨k,(ZF.ordinalMultiplication_mem_iff Z J ord ord product).mpr ⟨j,jh,b,bj,i,ih,ki⟩,b,bj,ki⟩
  have unique {t i j k} (tr : M.mem t R) (li : Rd_entry_d (l t) i F) (rj : Rd_entry_d (r t) j F)
      (h : GhNormPairSlot Z w R η F t k) : GhLexSlot Z η i j k := by
    obtain ⟨x,_,y,_,sp,i',_,j',_,xi,yj,v⟩ := h
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t (ff tr)) sp
    obtain rfl := fn.1.2 _ _ _ li xi
    obtain rfl := fn.1.2 _ _ _ rj yj
    exact v
  obtainₛ (point) G,gf,law := ⟪t ∈ R ↦ k ∈ δ | GhNormPairSlot(w,R,η,F,t,k)⟫ using J
  case value =>
    intro t tr
    have tf := ff tr
    have lr := rr (co.1.2.2 t tf)
    have hr := rr (co.2.1.2.2 t tf)
    obtain ⟨i,ih,ti⟩ := fn.2.2 _ lr
    obtain ⟨j,jh,tj⟩ := fn.2.2 _ hr
    obtain ⟨k,kd,h⟩ := total i j ih jh
    exact ⟨k,kd,⟨_,lr,_,hr,spl t tf,i,ih,j,jh,ti,tj,h⟩,fun v hv =>
      slot_unique Z (ord.mem ih) (ord.mem jh) h (unique tr ti tj hv)⟩
  have lift t (tr : M.mem t R) : ∃ i j k, M.mem i η ∧ M.mem j η ∧ M.mem k δ ∧ Rd_entry_d (l t) i F ∧
      Rd_entry_d (r t) j F ∧ Rd_entry_d t k G ∧ GhLexSlot Z η i j k := by
    obtain ⟨k,hk,tk⟩ := gf.2.2 t tr
    have tf := ff tr
    have lr := rr (co.1.2.2 t tf)
    have hr := rr (co.2.1.2.2 t tf)
    obtain ⟨i,ih,ti⟩ := fn.2.2 _ lr
    obtain ⟨j,jh,tj⟩ := fn.2.2 _ hr
    exact (show ∃ i j k, M.mem i η ∧ M.mem j η ∧ M.mem k δ ∧ Rd_entry_d (l t) i F ∧
      Rd_entry_d (r t) j F ∧ Rd_entry_d t k G ∧ GhLexSlot Z η i j k from
      ⟨i,j,k,ih,jh,hk,ti,tj,tk,unique tr ti tj ((law _ _).mp tk).2⟩)
  refine ⟨G,gf,?_,?_,law⟩
  · intro k kd
    obtain ⟨j,jh,b,bj,i,ih,ki⟩ := (ZF.ordinalMultiplication_mem_iff Z J ord ord product).mp kd
    obtain ⟨x,xr,xi⟩ := onto i ih
    obtain ⟨y,yr,yj⟩ := onto j jh
    obtain ⟨t,tr,sp⟩ := gh_split_pair Z real xr yr
    exact ⟨t,tr,(law _ _).mpr ⟨tr,x,xr,y,yr,sp,i,ih,j,jh,xi,yj,b,bj,ki⟩⟩
  · intro u v un vn
    let lt := GhRankLt (M:=M) η F
    have ul := gh_real_comp Z real co.1 un
    have ur := gh_real_comp Z real co.2.1 un
    have vl := gh_real_comp Z real co.1 vn
    have vr := gh_real_comp Z real co.2.1 vn
    apply gh_pc_congr Z (gh_pc_or Z real ad dc th (cmp ur vr)
      (gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (cmp vr ur))
        (gh_pc_not Z real ad dc th (cmp ur vr))) (cmp ul vl)))
    intro x xf
    obtain ⟨i,j,k,ih,jh,kh,ui,uj,uk,b,bm,ba⟩ := lift _ (rr (un.2.2 x xf))
    obtain ⟨i',j',k',ih',jh',kh',vi,vj,vk,b',bm',ba'⟩ := lift _ (rr (vn.2.2 x xf))
    have ev {P E D x y a b : M.Domain} (f : M.IsSetFunctionFromTo J D E P)
        (h : Rd_entry_d x a D) (q : Rd_entry_d y b D) :
        GhRankLt (M:=M) P D x y ↔ M.mem a b := by
      refine ⟨?_,fun e => ⟨a,f.output_mem_of_pairMember h,h,b,f.output_mem_of_pairMember q,q,e⟩⟩
      rintro ⟨a',_,xa,b',_,yb,ab⟩
      obtain rfl := f.1.2 _ _ _ h xa
      obtain rfl := f.1.2 _ _ _ q yb
      exact ab
    change lt (r (u x)) (r (v x)) ∨ (¬ lt (r (v x)) (r (u x)) ∧ ¬ lt (r (u x)) (r (v x))) ∧
      lt (l (u x)) (l (v x)) ↔ _
    have eq : (¬ lt (r (v x)) (r (u x)) ∧ ¬ lt (r (u x)) (r (v x))) ↔ j=j' := by
      refine (gh_test_equal_rank Z ord fn (rr (ur.2.2 x xf)) (rr (vr.2.2 x xf)) uj).trans ?_
      exact ⟨fun q => fn.1.2 _ _ _ q vj,fun e => e ▸ vj⟩
    exact (or_congr (ev fn uj vj) (and_congr eq (ev fn ui vi))).trans
      ((ZF.ordinalMultiplication_block_values_mem_iff Z J ord nonempty (ord.mem jh) (ord.mem jh')
        bm bm' ih ih' ba ba').symm.trans (ev gf uk vk).symm)


include real ad dc th in
set_option maxHeartbeats 2500000 in
theorem gh_norm_binary_relation (ord : M.IsOrdinal η) (nonempty : ∃ i, M.mem i η)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F)) (E : M.Domain) :
    GhBinaryTest Z w R θ (fun x y => ∃ i j,
      Rd_entry_d x i F ∧ Rd_entry_d y j F ∧ Rd_entry_d i j E) := by
  obtain ⟨δ,product,_⟩ := ZF.ordinalMultiplication_existsUnique Z J η ord
  obtain ⟨G,gf,go,gcmp,read⟩ := gh_lex_square_norm Z real ad dc th ord nonempty product fn onto @cmp
  obtainₛ B,defB := ⟪k ∈ δ | ∃ i ∈ η, ∃ j ∈ η,
    GhLexSlot(η,i,j,k) ∧ rd_entry0_sat_l(i,j,E)⟫ using J
  have unary := gh_saturated_norm_subset Z real ad dc th (ZF.ordinalMultiplication_isOrdinal Z J ord ord product)
    gf go @gcmp (fun k h => ((defB k).mp h).1)
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  apply gh_pc_binary Z real ad dc th co
  apply gh_pc_congr Z unary
  intro t tf
  have tr := (real.2 _).mpr (fn0_function_l K tf)
  have xr := (real.2 _).mpr (fn0_function_l K (co.1.2.2 t tf))
  have yr := (real.2 _).mpr (fn0_function_l K (co.2.1.2.2 t tf))
  constructor
  · rintro ⟨k,tk,kB⟩
    obtain ⟨_,x,_,y,_,sp,i,ih,j,jh,xi,yj,b,bj,ki⟩ := (read _ _).mp tk
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t tf) sp
    obtain ⟨_,v,vh,u,uh,⟨c,cu,kv⟩,vu⟩ := (defB _).mp kB
    obtain ⟨rfl,rfl⟩ := ZF.ordinalMultiplication_block_coordinates_unique Z J ord nonempty
      (ord.mem jh) (ord.mem uh) bj cu ih vh ki kv
    exact ⟨i,j,xi,yj,vu⟩
  · rintro ⟨i,j,xi,yj,ij⟩
    have ih := fn.output_mem_of_pairMember xi
    have jh := fn.output_mem_of_pairMember yj
    obtain ⟨b,bj,_⟩ := ZF.ordinalMultiplication_existsUnique Z J η (ord.mem jh)
    obtain ⟨k,ki,_⟩ := ZF.ordinalAddition_existsUnique Z J b (ord.mem ih)
    have tk := (read t k).mpr ⟨tr,l t,xr,r t,yr,spl t tf,i,ih,j,jh,xi,yj,b,bj,ki⟩
    exact ⟨k,tk,(defB _).mpr ⟨gf.output_mem_of_pairMember tk,i,ih,j,jh,⟨b,bj,ki⟩,ij⟩⟩

#print axioms gh_norm_binary_relation

#print axioms gh_lex_square_norm
end UltimateL.Intro.RankMarker
