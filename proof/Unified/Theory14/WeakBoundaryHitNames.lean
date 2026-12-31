import Actual.WeakExistence

/- Provide the names opened in the Local17 source using the original
Actual declarations. These exports introduce no new proof constants. -/
namespace G17Closed.Actual.Tight
export SHEClosed.Actual.Tight (gaussian_nonempty stable_nonempty gaussian_prescribed
  stable_exists Extension extended joined pull_driver)
end G17Closed.Actual.Tight

namespace G17Closed.Actual.Regularity
export SHEClosed.Actual.Regularity (gaussian_iff stable_iff)
end G17Closed.Actual.Regularity
