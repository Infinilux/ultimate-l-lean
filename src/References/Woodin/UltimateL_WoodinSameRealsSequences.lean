import UltimateL_WoodinDerivedHCSameReals
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNormalize

/-! # Sequences of reals transfer with the actual reals
A single ordinary real flattens an internal sequence of reals by paired
natural coordinates. When the checked Baire set is the actual upper
Baire set, that real and its entries are old. Separate the graph of the
lower real sequence without any lower choice axiom. The theorem does
not concern sequences of arbitrary ordinals or other objects. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u v

section Syntax
variable {M : Structure.{u}} {pc : OrderedPairConvention} (I₀ : pc.Interpretation M)
private set_predicate Real_sequence_digit_d / real_sequence_digit_m (N a k p) in M using I₀ :=
  ⟪∃ i j y, Np_d(N,i,j,k) ∧ rd_entry0_sat_l(i,y,a) ∧ rd_entry0_sat_l(j,p,y)⟫

private set_predicate Real_sequence_row_d / real_sequence_row_m (w N c i y) in M using I₀ :=
  ⟪∀ j ∈ w, ∀ p ∈ w,
    rd_entry0_sat_l(j,p,y) ↔ ∃ k ∈ w, Np_d(N,i,j,k) ∧ rd_entry0_sat_l(k,p,c)⟫
end Syntax

section LowerCoding
variable {M : Structure.{u}} (W : M.Models ZF)
local_alias "I₀" => kp_pair_l (ZF.modelsKP W)
theorem real_sequence_flatten {w R N a : M.Domain}
    (ba : Baire_d I₀ w R) (digits : Npair_d I₀ w N) (fa : Fn0_d w R a) :
    ∃ c, Fn0_d w w c ∧ ∀ i y, Rd_entry_d i y a → Real_sequence_row_d I₀ w N c i y := by
  let K := ZF.modelsKP W
  have fy {i y} (iy : Rd_entry_d i y a) := (ba.2 y).mp (fa.bound_l iy).2
  obtainₛ c, fc, read := ⟪k ∈ w ↦ p ∈ w | Real_sequence_digit_d(N,a,k,p)⟫ using I₀
  case total =>
    intro k kw
    obtain ⟨i,j,iw,jw,n⟩ := np_surj_l I₀ digits kw
    obtain ⟨y,_,iy⟩ := fa.2.1 i iw
    obtain ⟨p,_,jp⟩ := (fy iy).2.2 j jw
    exact ⟨p,i,j,y,n,iy,jp⟩
  case unique =>
    rintro k _ p q ⟨i,j,y,n,iy,jp⟩ ⟨l,m,z,n',lz,mq⟩
    obtain ⟨rfl,rfl⟩ := np_injective_l I₀ digits n n'
    have eq := (fn0_function_l K fa).1.2 i y z iy lz
    subst z
    exact (fy iy).1.2 j p q jp mq
  case bound =>
    rintro k p _ ⟨i,j,y,_,iy,jp⟩
    exact (fy iy).output_mem_of_pairMember jp
  refine ⟨c,fn0_of_function_l K fc,fun i y iy j jw p pw => ⟨?_,?_⟩⟩
  · intro yp
    obtain ⟨k,kw,pr⟩ := np_total_l I₀ digits (fa.bound_l iy).1 jw
    exact ⟨k,kw,pr,(read k p).mpr ⟨kw,i,j,y,pr,iy,yp⟩⟩
  · rintro ⟨k,kw,pr,kp⟩
    obtain ⟨_,i',j',y',pr',iy',jy'⟩ := (read k p).mp kp
    obtain ⟨rfl,rfl⟩ := np_injective_l I₀ digits pr pr'
    exact ((fn0_function_l K fa).1.2 i y' y iy' iy) ▸ jy'
end LowerCoding

section Moves
variable {M : Structure.{u}} {E : Structure.{v}} (W : M.Models ZF) (ZE : E.Models ZF)
variable (e : FullMap M E)
local_alias "I₀" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include W ZE in
private theorem sequence_rd_move (x y a : M.Domain) :
    Rd_entry_d x y a ↔ Rd_entry_d (e.map x) (e.map y) (e.map a) := by
  let ρ : Env M 3 := ⟨fun k => [x,y,a].get k,fun _ => x⟩
  exact (rd_entry0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (rd_entry0_delta_l ..) ρ).trans
      (rd_entry0_sat_l ZE.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))

include W ZE in
private theorem sequence_np_move (N i j k : M.Domain) :
    Np_d I₀ N i j k ↔ Np_d J (e.map N) (e.map i) (e.map j) (e.map k) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) ZE.1
  constructor
  · rintro ⟨p,hp,pn⟩
    exact ⟨e.map p,image_kpair_l e.map e.full hp,(entry p k N).mp pn⟩
  · rintro ⟨p,hp,pn⟩
    obtain ⟨p₀,pp⟩ := I₀.total i j
    have eq := kpair_unique_l E ZE.1 (image_kpair_l e.map e.full pp) hp
    exact ⟨p₀,pp,(entry p₀ k N).mpr (eq.symm ▸ pn)⟩

include W ZE in
theorem real_sequence_row_moves {w N c i y : M.Domain} :
    Real_sequence_row_d I₀ w N c i y ↔
      Real_sequence_row_d J (e.map w) (e.map N) (e.map c) (e.map i) (e.map y) := by
  have same j p : Rd_entry_d j p y ↔ Rd_entry_d (e.map j) (e.map p) (e.map y) :=
    sequence_rd_move W ZE e j p y
  have right j p :
      (∃ k, M.mem k w ∧ Np_d I₀ N i j k ∧ Rd_entry_d k p c) ↔
      (∃ k, E.mem k (e.map w) ∧ Np_d J (e.map N) (e.map i) (e.map j) k ∧ Rd_entry_d k (e.map p) (e.map c)) := by
    constructor
    · rintro ⟨k,kw,pr,ck⟩
      exact ⟨e.map k,e.mem.mpr kw,(sequence_np_move W ZE e N i j k).mp pr,(sequence_rd_move W ZE e k p c).mp ck⟩
    · rintro ⟨k,kw,pr,ck⟩
      obtain ⟨r,rw,rfl⟩ := (e.full w k).mp kw
      exact ⟨r,rw,(sequence_np_move W ZE e N i j r).mpr pr,(sequence_rd_move W ZE e r p c).mpr ck⟩
  constructor
  · intro h j jw p pw
    obtain ⟨j',jw',rfl⟩ := (e.full w j).mp jw
    obtain ⟨p',pw',rfl⟩ := (e.full w p).mp pw
    exact (same j' p').symm.trans ((h j' jw' p' pw').trans (right j' p'))
  · intro h j jw p pw
    exact (same j p).trans ((h (e.map j) (e.mem.mpr jw) (e.map p) (e.mem.mpr pw)).trans (right j p).symm)

include W ZE in
/-- Lower ZF suffices. The same checked real set captures every upper
ω-sequence of reals; no DC or choice is used to build it downstairs. -/
theorem real_sequence_image_of_same_reals {w R : M.Domain}
    (ba : Baire_d I₀ w R) (baE : Baire_d J (e.map w) (e.map R))
    {a : E.Domain} (fa : Fn0_d (e.map w) (e.map R) a) :
    ∃ g : M.Domain, Fn0_d w R g ∧ e.map g = a := by
  obtain ⟨N,digits⟩ := npair_exists_l I₀ W ba.1
  have dE := kq_digits_image_l W ZE e.map e.inj e.full digits
  obtain ⟨c,fc,rows⟩ := real_sequence_flatten ZE baE dE fa
  obtain ⟨b,br,rfl⟩ := (e.full R c).mp ((baE.2 c).mpr (fn0_function_l (ZF.modelsKP ZE) fc))
  have unique {i y z : E.Domain} (yr : E.mem y (e.map R)) (zr : E.mem z (e.map R))
      (hy : Real_sequence_row_d J (e.map w) (e.map N) (e.map b) i y)
      (hz : Real_sequence_row_d J (e.map w) (e.map N) (e.map b) i z) : y = z := by
    have fy := (baE.2 y).mp yr
    have fz := (baE.2 z).mp zr
    apply fy.1.1.eq_of_pairMember_iff ZE.1 fz.1.1
    intro k p
    exact ⟨fun kp => (hz k (fy.input_mem_of_pairMember kp) p (fy.output_mem_of_pairMember kp)).mpr
      ((hy k (fy.input_mem_of_pairMember kp) p (fy.output_mem_of_pairMember kp)).mp kp),
      fun kp => (hy k (fz.input_mem_of_pairMember kp) p (fz.output_mem_of_pairMember kp)).mpr
        ((hz k (fz.input_mem_of_pairMember kp) p (fz.output_mem_of_pairMember kp)).mp kp)⟩
  obtainₛ g, fg, read := ⟪i ∈ w ↦ y ∈ R | y ∈ R ∧ Real_sequence_row_d(w,N,b,i,y)⟫ using I₀
  case total =>
    intro i iw
    obtain ⟨v,vr,iv⟩ := fa.2.1 (e.map i) (e.mem.mpr iw)
    obtain ⟨y,yr,rfl⟩ := (e.full R v).mp vr
    exact ⟨y,yr,(real_sequence_row_moves W ZE e).mpr (rows _ _ iv)⟩
  case unique =>
    rintro i _ y z ⟨yr,hy⟩ ⟨zr,hz⟩
    exact e.inj (unique (e.mem.mpr yr) (e.mem.mpr zr)
      ((real_sequence_row_moves W ZE e).mp hy) ((real_sequence_row_moves W ZE e).mp hz))
  refine ⟨g,fn0_of_function_l (ZF.modelsKP W) fg,?_⟩
  have im := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full fg
  apply im.1.1.eq_of_pairMember_iff ZE.1 (fn0_function_l (ZF.modelsKP ZE) fa).1.1
  intro i y
  constructor
  · intro iy
    obtain ⟨i₀,y₀,low,rfl,rfl⟩ := (image_entries_l e.map e.full fg.1.1 i y).mp iy
    obtain ⟨v,vr,iv⟩ := fa.2.1 (e.map i₀) (im.input_mem_of_pairMember iy)
    have yR := ((read i₀ y₀).mp low).2.1
    have yRow := (real_sequence_row_moves W ZE e).mp ((read i₀ y₀).mp low).2.2
    exact (unique vr (e.mem.mpr yR) (rows _ _ iv) yRow) ▸ iv
  · intro iy
    obtain ⟨z,zr,iz⟩ := im.2.2 i (fa.bound_l iy).1
    obtain ⟨i₀,z₀,low,rfl,rfl⟩ := (image_entries_l e.map e.full fg.1.1 i z).mp iz
    have zRow := (real_sequence_row_moves W ZE e).mp ((read i₀ z₀).mp low).2.2
    exact (unique zr (fa.bound_l iy).2 zRow (rows _ _ iy)) ▸ iz

#print axioms real_sequence_image_of_same_reals
end Moves
end UltimateL.Intro.WeakCollapse
