import UltimateL_WoodinGHOriginalColumn
import UltimateL_WoodinGHContinuous
import UltimateL_WoodinWadgeAD

/-! The signed Wadge degree of a decoded parameter is strictly below
the degree of the marked diagonal of its own membership code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g x E A B Y S D H : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)

include real in
theorem gh_original_closed (orig : GhOriginalSeed (M := M) R x A S Y)
    (hy : M.mem H Y) (br : M.MemberSubset B R)
    (le : EitherReduces (M := M) w R B H) : M.mem B Y := by
  obtain ⟨_,rs,ry⟩ := orig.members
  obtain ⟨_,seed,tr,⟨sy,ready⟩,⟨β,lim,lev,_⟩,_⟩ := orig
  obtain ⟨T,ty,wy,tc⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) ry
  obtain ⟨p,bp,hp⟩ := gh_basis_of_native Z real tr sy rs wy ready.2.2
  have eq := bp.reals.1.eq_l Z.1 real.1
  have red := (gh_signed_iff_either_reduces Z real (F := p.T) (eq ▸ bp.finite) br).mpr le
  obtain ⟨U,su⟩ := seed_exists Z B R
  have uy := gh_limit_seed_of_signed_preimage Z lim seed.transitive lev ry hy ty tc hp bp red su
  obtain ⟨t,pa,tc'⟩ := su
  exact tr t (tr U uy t tc'.2.1) B ((pa B).mpr (.inl rfl))

include real ad in
theorem gh_original_below_omitted (orig : GhOriginalSeed (M := M) R x A S Y)
    (br : M.MemberSubset B R) (out : ¬ M.mem B Y) :
    Reduces (M := M) w R A B ∧ ¬ EitherReduces (M := M) w R B A := by
  have strict : ¬ EitherReduces (M := M) w R B A := fun le =>
    out (gh_original_closed Z real orig orig.members.1 br le)
  refine ⟨?_,strict⟩
  obtain ⟨C,cm⟩ := cm_exists_l K R B
  apply (unary_wadge_semilinearity_of_ad Z real ad B A C br orig.1 cm).resolve_right
  rintro ⟨h,m,law⟩
  apply strict
  refine .inr ⟨h,m,fun y yr u ur yu => ?_⟩
  have iff := ((cm y).symm.trans (law y yr u ur yu))
  exact ⟨fun yb ua => (iff.mpr ua).2 yb,
    fun no => Classical.byContradiction fun nb => no (iff.mp ⟨yr,nb⟩)⟩

/-- Only the bits at ((b,f),b) are consulted. -/
def GhMarkedDiagonal (w R f g E D : M.Domain) : Prop :=
  M.MemberSubset D R ∧ ∀ b, M.mem b R → ∀ a c,
    GhCodePair w f g b f a → GhCodePair w f g a b c → (M.mem b D ↔ M.mem c E)

include Z in
private theorem gh_pair_digit_both {x y u v c d i : M.Domain}
    (idx : Kc_index_d J w f g) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (p : GhCodePair w f g x y c) (q : GhCodePair w f g u v d) (iw : M.mem i w)
    (l : ∀ j, Rd_entry_d i j x → Rd_entry_d i j u)
    (r : ∀ j, Rd_entry_d i j y → Rd_entry_d i j v) :
    ∀ j, Rd_entry_d i j c → Rd_entry_d i j d := by
  intro j ij
  obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
  obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
  obtain ⟨k,kw,ik⟩ := q.1.2.1 i iw
  have s := (idx.read j a b).mp (p.2 i iw a aw b bw j (p.1.bound_l ij).2 ia ib ij)
  have t := (idx.read k a b).mp (q.2 i iw a aw b bw k kw (l a ia) (r b ib) ik)
  exact (oc_pair_unique_l J Z t.2.2 s.2.2) ▸ ik

include real idx in
set_option maxHeartbeats 1400000 in
theorem gh_marked_diagonal_exists (E : M.Domain) :
    ∃ D, GhMarkedDiagonal (M := M) w R f g E D ∧ Reduces (M := M) w R D E := by
  have fn y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtainₛ (point) h,funh,read := ⟪y ∈ R ↦ c ∈ R | c ∈ R ∧ ∃ a,
    GhCodePair(w,f,g,y,f,a) ∧ GhCodePair(w,f,g,a,y,c)⟫ using J
  case total =>
    intro y yr
    obtain ⟨a,p⟩ := gh_codePair_exists Z real.1 idx (fn y yr) idx.fst
    obtain ⟨c,q⟩ := gh_codePair_exists Z real.1 idx p.1 (fn y yr)
    exact ⟨c,(real.2 c).mpr (fn0_function_l K q.1),a,p,q⟩
  case unique =>
    rintro y yr c d ⟨_,a,p,q⟩ ⟨_,b,r,s⟩
    obtain rfl := gh_pair_unique Z idx (fn y yr) idx.fst p r
    exact gh_pair_unique Z idx p.1 (fn y yr) q s
  have m : Map (M := M) w R h := by
    refine ⟨fn0_of_function_l K funh,?_⟩
    intro y yr c _ yc i iw
    obtain ⟨n,sn,nw⟩ := real.1.1.2 i iw
    refine ⟨n,nw,?_⟩
    intro u _ d _ ud near
    obtain ⟨_,_,a,p,q⟩ := (read y c).mp yc
    obtain ⟨_,_,b,r,s⟩ := (read u d).mp ud
    have e := near i sn.predecessor_mem
    exact gh_pair_digit_both Z idx p.1 (fn y yr) q s iw
      (gh_pair_same_digit Z idx (fn y yr) idx.fst p r iw e) e
  obtainₛ D,law := ⟪y ∈ R | ∃ c ∈ E, rd_entry0_sat_l(y,c,h)⟫
  have hit y (yr : M.mem y R) c (yc : Rd_entry_d y c h) : M.mem y D ↔ M.mem c E := by
    refine (law y).trans ⟨?_,fun ce => ⟨yr,c,ce,yc⟩⟩
    rintro ⟨_,d,de,yd⟩
    exact funh.1.2 _ _ _ yd yc ▸ de
  refine ⟨D,⟨fun y yd => ((law y).mp yd).1,?_⟩,h,m,fun y yr c _ => hit y yr c⟩
  intro y yr a c p q
  exact hit y yr c ((read y c).mpr ⟨yr,(real.2 c).mpr (fn0_function_l K q.1),a,p,q⟩)

include real idx in
theorem gh_diagonal_outside (orig : GhOriginalSeed (M := M) R x A S Y)
    (cols : GhReadsColumns (M := M) w R f g E Y)
    (diag : GhMarkedDiagonal (M := M) w R f g E D) : ¬ M.mem D Y := by
  intro dy
  obtain ⟨_,lim,lev,_⟩ := orig.2.2.2.2.1
  have ry := orig.members.2.2
  obtain ⟨C,cy,cm⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .diff ry dy ry
  obtain ⟨b,br,col⟩ := cols C cy
  have bf := fn0_of_function_l K ((real.2 b).mp br)
  obtain ⟨a,p⟩ := gh_codePair_exists Z real.1 idx bf idx.fst
  obtain ⟨c,q⟩ := gh_codePair_exists Z real.1 idx p.1 bf
  have neg : M.mem b D ↔ ¬ M.mem b D :=
    (diag.2 b br a c p q).trans ((col b br a c p q).symm.trans
      ((show Cm_d R D C from cm) b |>.trans (and_iff_right br)))
  exact iff_not_self neg

include real ad dc idx in
theorem gh_original_strict (er : M.MemberSubset E R) (xr : M.mem x R)
    (yes : Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i => [x,f,g].get i)) :
    ∃ A S Y D, GhOriginalSeed (M := M) R x A S Y ∧ GhReadsColumns (M := M) w R f g E Y ∧
      GhMarkedDiagonal (M := M) w R f g E D ∧ ¬ M.mem D Y ∧
      Reduces (M := M) w R D E ∧ Reduces (M := M) w R A D ∧
      ¬ EitherReduces (M := M) w R D A ∧ ¬ EitherReduces (M := M) w R E A := by
  obtain ⟨A,S,Y,orig,cols⟩ := gh_original_columns Z real dc idx er xr yes
  obtain ⟨D,diag,red⟩ := gh_marked_diagonal_exists Z real idx E
  have out := gh_diagonal_outside Z real idx orig cols diag
  obtain ⟨lower,strict⟩ := gh_original_below_omitted Z real ad orig diag.1 out
  exact ⟨A,S,Y,D,orig,cols,diag,out,red,lower,strict,
    fun back => strict (either_reduces_trans Z real (.inl red) back)⟩

#print axioms gh_original_closed
#print axioms gh_original_below_omitted
#print axioms gh_marked_diagonal_exists
#print axioms gh_diagonal_outside
#print axioms gh_original_strict
end UltimateL.Intro.RankMarker
