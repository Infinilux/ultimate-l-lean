import ColumnFactorOldRealAlign
import ColumnZhuFactorIdentityReal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

include ZE in
theorem zhu_factor_old_real_equal (e : FullMap M E) {w R P L V F X g y p : M.Domain} {H Q h B a : E.Domain}
    (real : Baire_d J w R)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X) (gX : M.mem g X)
    (yr : M.mem y R)
    (pg : E.mem (e.map p) H) (hit : ∀x,M.mem x p→Rd_entry_d x y g)
    (read : FactorCollapseRead e X H Q h B)
    (ar : Fn0_d (e.map w) (e.map w) a)
    (digits : ∀ n v,M.mem n w → M.mem v w →
      (Rd_entry_d (e.map n) (e.map v) a ↔ GroundLarge (fun q=>E.mem (e.map q) H)
          (fun x=>∃ t,Rd_entry_d x t g ∧ Rd_entry_d n v t))) :
    a=e.map y := by
  have yf := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ((real.2 y).mp yr)
  apply factor_real_equal ZE e read ar (fn0_of_function_l KE yf)
  intro n v nw vw
  refine (digits n v nw vw).trans (?_ : _ ↔ Rd_entry_d n v y) |>.trans
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 n v y)
  constructor
  · rintro ⟨q,qg,law⟩
    obtain ⟨u,ug,up,uq⟩ := gen.directed p q pg qg
    obtain ⟨x,xu⟩ := zhu_body_nonempty Z real pc (gen.proper u ug).1
    obtain ⟨t,xt,nt⟩ := law x (((order u q).mp uq).2.2 x xu)
    have xy := hit x (((order u p).mp up).2.2 x xu)
    have ty := (fn0_function_l K ((secs g).mp gX).1).1.2 x t y xt xy
    exact ty ▸ nt
  · intro ny
    exact ⟨p,pg,fun x xp=>⟨y,hit x xp,ny⟩⟩

#print axioms zhu_factor_old_real_equal
end UltimateL.RouteCol
